import Universal.RAM.Lists

/-! # Coordinates along a line -/

noncomputable section
namespace Universal.RAM
open Alg
abbrev Plot := List Place

def positions : Items → ℝ → ℝ → Plot
  | [],_,_ => []
  | i :: r,x,y => ⟨i.p,x,y⟩ :: positions r (x+i.q.w) y

theorem positions_len (s : Items) (x y : ℝ) : (positions s x y).length = s.length := by
  induction s generalizing x <;> simp [positions, *]

theorem line_data (s : Items) (x y h : ℝ) (ok : ∀ p ∈ pads s, p.h ≤ h) :
    (line s x y h ok).data = positions s x y := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    let u := (List.forall_mem_cons.mp ok).2
    change (⟨i.p,x,y⟩ : Place) :: (line s (x+i.q.w) y h u).data =
      _ :: positions s (x+i.q.w) y
    exact congrArg (List.cons (⟨i.p,x,y⟩ : Place)) (ih _ u)

theorem ranked_data (s : Items) (x : ℝ) (test : ℝ → Prop)
    (ord : (pads s).Pairwise fun a b => ∀ t, test t → t < b.h → t < a.h) :
    (rankedLine s x test ord).data = positions s x 0 := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    let u := (List.pairwise_cons.mp ord).2
    change (⟨i.p,x,0⟩ : Place) :: (rankedLine s (x+i.q.w) test u).data =
      _ :: positions s (x+i.q.w) 0
    exact congrArg (List.cons (⟨i.p,x,0⟩ : Place)) (ih _ u)

abbrev LineIn := Items × ℝ × ℝ
def lineCtx : Ctx (Config × LineIn) LineIn := ⟨Prod.fst,Prod.snd,fun i => i.2.1.length⟩
def lineBack : Ctx (Config × Place × Plot) (Place × Plot) := ⟨Prod.fst,Prod.snd,fun _ => 0⟩

theorem placeLine : Has lineCtx fun i => positions i.2.1 i.2.2.1 i.2.2.2 := by
  apply recursive (fun _ => 0) 2 ((lineBack.input.fst.cons lineBack.input.snd).inl (D := LineIn))
  let b := lineCtx.reweight (fun _ => 0)
  have s : Has b (fun i => i.2.1) := b.input.fst
  apply Makes.list s
  · exact b.nil.res.inl.makes fun i =>
      .stop (by rw [show i.1.2.1 = [] from i.2]; rfl) (by omega)
  · let d := b.on (fun i => i.2.1 ≠ [])
    have a := d.input.fst.head (fun i => i.2)
    have x := d.input.snd.fst
    have y := d.input.snd.snd
    refine ((a.p.put x y).pair (d.input.fst.tail.pair ((x.add a.q.w).pair y))).inr.makes ?_
    rintro ⟨⟨g,_|⟨i,s⟩,x,y⟩,e⟩
    · exact (e rfl).elim
    exact .back (g,s,x+i.q.w,y) (g,Place.mk i.p x y,positions s (x+i.q.w) y)
      rfl rfl rfl rfl (by simp [lineCtx,lineBack];omega)

theorem Has.positions {I A : Type} {c : Ctx I A} {s : I → Items} {x y : I → ℝ}
    (h : Has c s) (n : Size c s) (u : Has c x) (v : Has c y) :
    Has c fun i => RAM.positions (s i) (x i) (y i) :=
  placeLine.use (fun i => (c.g i,s i,x i,y i)) (h.pair (u.pair v)) n.len

end Universal.RAM
