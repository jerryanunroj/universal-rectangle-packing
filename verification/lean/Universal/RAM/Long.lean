import Universal.RAM.Empty

/-! # Long-base tests and final division into groups -/

noncomputable section
namespace Universal.RAM
open Alg

section
variable {P T R A B N : Tiles} {S F : Tile} {d : ℝ} {M : Model} {n : ℕ}

theorem long_nil (g : Grid M n) (u : Trial P S T F W H n) (v : Groups P S T F R d A B N)
    (a : Plan A (gap P/2) S.h) (b : Plan B (gap P) S.h)
    (e : N = []) (w : Groups P S T F R d A B []) :
    (endLong g u v a b).val.output.data =
      (Alg.empty g u w (asPivot w.toLong (cut P H Hpos.le w.wide)) a b).val.output.data := by
  subst N
  rfl
end

variable {I X : Type} {c : Ctx I X} {P T R A B N : I → Tiles} {S F : I → Tile}
  {d : I → ℝ} {half : ∀ i, Plan (A i) (gap (P i)/2) (S i).h}
  {whole : ∀ i, Plan (B i) (gap (P i)) (S i).h}

theorem Has.endLong (k : Scale c) (p : Has c P) (s : Has c S) (f : Has c F)
    (a : Has c A) (b : Has c B) (n : Has c N)
    (ha : Draw c fun i => (half i).output.data)
    (hb : Draw c fun i => (whole i).output.data)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) W H (c.g i).n)
    (v : ∀ i, Groups (P i) (S i) (T i) (F i) (R i) (d i) (A i) (B i) (N i)) :
    Has c fun i => (Alg.endLong (g i) (u i) (v i) (half i) (whole i)).val.output.data := by
  have np := (k.long u fun i => (v i).toLong).1
  have l := (p.cross np c.H (fun _ => Hpos.le) (fun i => (v i).wide)).snd.fst.h
  apply n.list
  · let J := {i // N i = []}
    have w (i : J) : Groups (P i.1) (S i.1) (T i.1) (F i.1) (R i.1) (d i.1) (A i.1) (B i.1) [] :=
      Eq.mp (congrArg (Groups (P i.1) (S i.1) (T i.1) (F i.1) (R i.1) (d i.1) (A i.1) (B i.1))
        i.2) (v i.1)
    apply (Has.noLarge (half := fun i : J => half i.1) (whole := fun i : J => whole i.1)
      k.res p.res s.res f.res l.res a.res b.res ha.res hb.res (fun i => g i.1)
      (fun i => u i.1) w (fun i => asPivot (w i).toLong (Alg.cut _ _ Hpos.le (w i).wide))).congr
    intro i
    exact (long_nil _ _ _ _ _ i.2 _).symm
  · have h (i : {i // N i ≠ []}) : ¬(N i.1).isEmpty = true := by simpa using i.2
    simp only [Alg.endLong,h]
    apply Has.finish k.res
    · exact p.res
    · exact f.res
    · exact n.res
    · exact l.res
    · exact ha.res
    · exact hb.res
    · exact fun i => v i.1
    · exact fun i => (v i.1).nonempty_room (asPivot (v i.1).toLong
        (Alg.cut _ _ Hpos.le (v i.1).wide)) i.2
    · exact fun i => le_trans (Nat.le_add_right _ _) ((Nat.le_add_right _ _).trans (u i.1).size)

theorem Has.divide (k : Scale c) (p : Has c P) (s : Has c S) (f : Has c F) (r : Has c R)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) W H (c.g i).n)
    (v : ∀ i, Long (P i) (S i) (T i) (F i) (R i) (d i))
    (pass : ∀ i, Universal.block (P i) (Z (F i))+(F i).h ≤ W) :
    Has c fun i => (Alg.divide (g i) (u i) (v i) (pass i)).val.output.data := by
  obtain ⟨np,nr⟩ := k.long u v
  let gap' i := gap (P i)
  have z : Has c gap' := c.W.sub (p.width np)
  let test := fun i (q : Tile) => q.w ≤ gap' i
  let t := (c.each gap' R).input
  have x := r.parts nr z test (t.snd.w.le t.fst)
  have m := (nr.ofParts test).1
  let small := fun i => (Alg.parts (R i) (test i)).yes
  let high := fun i (q : Tile) => gap' i < q.h
  let b := (c.each gap' small).input
  have y := x.fst.parts m z high (b.fst.lt b.snd.h)
  obtain ⟨na,nb⟩ := m.ofParts high
  have price := p.allowance np s f
  simp only [Alg.divide]
  apply fork (fun _ => showJob) (price.le (y.fst.area na))
  · intro J j he
    simp only [showJob]
    apply Has.recheck (k.pull j)
    · exact p.pull j
    · exact s.pull j
    · exact f.pull j
    · exact c.W.pull j
    · exact c.H.pull j
    · exact y.fst.pull j
    · exact (f.cons (y.snd.cat x.snd nb)).pull j
    · exact price.pull j
  · intro J j he
    apply fork (fun _ => showJob) ((price.le (y.snd.area nb)).pull j)
    · intro K t h
      let q := j ∘ t
      simp only [showJob]
      apply Has.recheck (k.pull q)
      · exact p.pull q
      · exact s.pull q
      · exact f.pull q
      · exact c.W.pull q
      · exact c.H.pull q
      · exact y.snd.pull q
      · exact (f.cons (y.fst.cat x.snd na)).pull q
      · exact price.pull q
    · intro K t h
      let q := j ∘ t
      simp only [showJob]
      apply Has.endLong (k.pull q)
      · exact p.pull q
      · exact s.pull q
      · exact f.pull q
      · exact y.fst.pull q
      · exact y.snd.pull q
      · exact x.snd.pull q
      · simp only [halfGap,row_eq]
        exact (y.fst.row na).pull q
      · refine Draw.ofPlan ?_ (nb.pull q)
        apply Has.whole (k.pull q)
        · exact p.pull q
        · exact s.pull q
        · exact c.W.pull q
        · exact y.snd.pull q

end Universal.RAM
