import Universal.RAM.ShelfLevel

/-! # Amortized cost of the shelf algorithm

The parent pays for a query, a prefix of the remaining flat pieces,
and two traversals of the resulting shelf. The copy on return traverses
only this shelf. The unprocessed standing suffix is carried forward. -/

noncomputable section
namespace Universal.RAM
open Alg
namespace Level

abbrev Args := Tiles × Bool × ℝ × Tiles × ℝ × ℝ × ℝ × Item × Items
def pot (i : Level) := i.a.rest.length + (i.s.length+1)*(10+extra i.P i.slow)
def tx (i : Level) := i.q.visits + if e : i.bad then 0 else (collect ⟨i,e⟩).head.length
def arg (i : Level) : Args := (i.P,i.slow,i.D,i.a.rest,i.a.x,i.B,i.u,i.f,i.s)
def ctx : Ctx Level Args := ⟨Level.g,arg,pot⟩
def resume : Ctx (Config × Plot × Option Plot) (Plot × Option Plot) :=
  ⟨Prod.fst,Prod.snd,fun i => i.2.1.length⟩

theorem charge (i : Level) : tx i+1 ≤ 2*(pot i+1) := by
  have h := i.q.count
  unfold tx pot
  rw [add_mul i.s.length 1,one_mul,Nat.mul_add i.s.length]
  split
  · omega
  · rename_i e
    have t := congrArg List.length (collect ⟨i,e⟩).eq
    rw [List.length_append] at t
    change i.s.length = _ at t
    omega

theorem pay (v : Pass) (j : Item) (r : Items) (e : (collect v).rest = j :: r) :
    tx v.1+1+((rowPlot v).length+1)+2*(pot (next v j r e)+1) ≤ 2*(pot v.1+1) := by
  have h := v.1.q.count
  have t := congrArg List.length (collect v).eq
  rw [e,List.length_append,List.length_cons] at t
  rw [tx,dite_eq_right v.2,rowPlot,positions_len,batch,List.length_cons]
  change (v.1.q.visits+(collect v).head.length) + 1 + ((collect v).head.length+1+1) + 2*(v.1.q.next.rest.length+(r.length+1)*(10+extra v.1.P v.1.slow)+1)
    ≤ 2*(v.1.a.rest.length+(v.1.s.length+1)*(10+extra v.1.P v.1.slow)+1)
  rw [t,add_mul (_+(r.length+1)) 1,one_mul,add_mul (collect v).head.length,
    Nat.mul_add (collect v).head.length]
  omega

theorem back : Has resume fun j =>
    (Sum.inl (prepend j.2.1 j.2.2) : Option Plot ⊕ Args) := by
  apply resume.input.snd.option
  · intro J j x h a
    have l : Size resume (fun i => i.2.1) := resume.base
    apply (((resume.input.fst.pull j).cat a (l.pull j)).some.inl).congr
    intro i
    rw [prepend,show (j i).2.2 = some (x i) from h i];rfl
  · intro J j h
    apply (resume.pull j).none.inl.congr
    intro i
    rw [prepend,show (j i).2.2 = none from h i];rfl

theorem machine : Has ctx out := by
  apply recursive tx 2 back
  let d := ctx.reweight tx
  have t := d.input
  have P : Has d Level.P := t.fst
  have b : Has d Level.slow := t.snd.fst
  have D : Has d Level.D := t.snd.snd.fst
  have l := t.snd.snd.snd
  have w := l.snd.snd
  have B : Has d Level.B := w.fst
  have u : Has d Level.u := w.snd.fst
  have f : Has d Level.f := w.snd.snd.fst
  have s : Has d Level.s := w.snd.snd.snd
  have Z : Has d z := D.sub f.q.h
  have g : Has d (fun i => (i.q.val,i.q.next.rest,i.q.next.x)) :=
    Has.query Level.a zle P b l.fst l.snd.fst Z (Bound.by_le fun _ => Nat.le_add_right _ _)
  have test : Has d (fun i => decide i.bad) := (Z.lt u).either (B.lt (g.fst.add f.q.w))
  apply Makes.split test
  · exact d.none.res.inl.makes fun i => .stop (i.1.fail i.2).symm (charge i.1)
  let c : Ctx Pass Args := d.on _
  have n : Size c (fun v => (collect v).head) := by
    apply Size.of_le
    intro v
    change _ ≤ tx v.1
    rw [tx,dite_eq_right v.2]
    exact Nat.le_add_left _ _
  have R : Has c (fun v => ((collect v).head,(collect v).rest)) :=
    s.res.takeRun ((B.sub g.fst).sub f.q.w).res room_nn
      (n.len.inc.le fun i => (collect i).bound)
  have a : Has c rowPlot :=
    (f.res.cons R.fst).positions (n.cons _) g.fst.res Z.res
  apply Makes.list R.snd
  · exact a.some.res.inl.makes fun i => .stop (last i.1 i.2).symm (charge _)
  · let E := fun v => (collect v).rest ≠ []
    have r : Has (c.on E) (fun i => (collect i.1).rest) := R.snd.res
    have j := r.head (fun i => i.2)
    have state := P.pair (b.pair (Z.pair (g.snd.fst.pair (g.snd.snd.pair B))))
    have p := (state.res (p := fun i => ¬i.bad)).res (p := E)
    have args := p.fst.pair (p.snd.fst.pair (p.snd.snd.fst.pair
      (p.snd.snd.snd.fst.pair (p.snd.snd.snd.snd.fst.pair
      (p.snd.snd.snd.snd.snd.pair (u.res.res.pair (j.pair r.tail)))))))
    refine (a.res.pair args).inr.makes ?_
    intro i
    let v := i.1
    let head := (collect v).rest.head i.2
    let tail := (collect v).rest.tail
    have e : (collect v).rest = head :: tail := (List.cons_head_tail i.2).symm
    let z := next v head tail e
    exact .back z (v.1.g,rowPlot v,z.out) rfl
      (congrArg Sum.inl (continueWith v head tail e).symm) rfl rfl (pay v head tail e)

end Level

theorem Has.sweep {I A : Type} {c : Ctx I A}
    {P : I → Tiles} {s : I → Items} {t : I → Item}
    {b : I → Bool} {B D u : I → ℝ}
    (l : Has c P) (n : Size c P) (f : Has c t) (r : Has c s) (m : Size c s)
    (a : Has c b) (x : Has c B) (y : Has c D) (z : Has c u)
    (ord : ∀ i, b i = false → Desc Tile.h (P i))
    (o : ∀ i, Desc Tile.h (pads (t i :: s i))) (sm : ∀ i, ∀ p ∈ pads (s i), p.w ≤ u i)
    (few : ∀ i, b i = true → (s i).length ≤ limit) :
    Has c fun i => picture (Alg.sweep (Cursor.start (P i) (b i) (D i) (ord i))
      (B i) (u i) (t i) (s i) (o i) (sm i)).result := by
  let j (i : I) : Level := ⟨c.g i,P i,b i,D i,Cursor.start _ _ _ (ord i),
    B i,u i,t i,s i,o i,sm i⟩
  have v := l.pair (a.pair (y.pair (l.pair (c.zero.pair (x.pair (z.pair (f.pair r)))))))
  apply Level.machine.use j v
  apply (n.len.add ((m.len.inc.mul 10).add (n.len.mul (limit+1)))).le
  intro i
  change (P i).length+((s i).length+1)*(10+extra (P i) (b i)) ≤ _
  rw [Nat.mul_add, Nat.mul_comm _ 10]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  unfold extra
  split
  · exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (few i (by assumption)))
  · simp

end Universal.RAM
