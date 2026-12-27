import Universal.RAM.Pick

/-! # Gap plans with one or two pieces, and a strip -/

noncomputable section
namespace Universal.RAM
open Alg

variable {I A : Type} {c : Ctx I A} {l : I → Tiles} {b u d : I → ℝ} {x y : I → Tile}

theorem Has.all {D : Type} {v : I → D} (a : Has c l) (n : Size c l) (w : Has c v)
    (f : I → Tile → Prop) [∀ i, DecidablePred (f i)]
    (e : Has (c.each v l) fun i => decide (f i.1.1 i.1.2)) :
    Has c fun i => decide (∀ p ∈ l i, f i p) := by
  have q := w.filter a n (fun i t => !decide (f i t)) e.neg
  apply q.empty.congr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff]

theorem Has.mixed (a : Has c x) (z : Has c y) (t : Has c u) (g : ∀ i, Gap (b i) (u i) (d i))
    (hx : ∀ i, (x i).w ≤ (x i).h ∧ (x i).h ≤ u i ∧ (x i).w ≤ b i)
    (hy : ∀ i, (y i).w ≤ (y i).h ∧ (y i).h ≤ u i ∧ (y i).w ≤ b i)
    (ax : ∀ i, (x i).area < d i^2) (ay : ∀ i, (y i).area < d i^2)
    (hyb : ∀ i, (y i).h ≤ b i) (h₁ : ∀ i, 3*d i ≤ u i) (h₂ : ∀ i, 3*d i ≤ 2*b i) :
    Has c fun i => (Alg.mixed (g i) (hx i) (hy i) (ax i) (ay i) (hyb i) (h₁ i) (h₂ i)).output.data := by
  simp only [Alg.mixed]
  apply fork (fun _ => display) ((a.h.add z.w).le t)
  · intro J j h
    exact (a.origin.above z.origin.swap a.h).has.pull j
  · intro J j h
    simp only [display,row_eq]
    exact ((a.cons z.single).row ((c.one_size _).cons _)).has.pull j

theorem Has.gapPair (a : Has c x) (z : Has c y) (w : Has c b) (t : Has c u)
    (g : ∀ i, Gap (b i) (u i) (d i)) (h : ∀ i, Small (b i) (u i) [x i,y i])
    (m : ∀ i, Mode (b i) (u i) (d i) [x i,y i])
    (ax : ∀ i, (x i).area < d i^2) (ay : ∀ i, (y i).area < d i^2) :
    Has c fun i => (Alg.pair (g i) (h i) (m i) (ax i) (ay i)).output.data := by
  have row := (a.cons z.single).row ((c.one_size _).cons _)
  simp only [Alg.pair]
  apply fork (fun _ => display) (a.h.le w)
  · intro J j he
    apply fork (fun _ => display) ((z.h.le w).pull j)
    · intro K k hk
      exact row.swap.has.pull (j ∘ k)
    · intro K k hk
      let f := j ∘ k
      simp only [display,Plan.perm,replace_eq]
      exact (z.pull f).mixed (a.pull f) (t.pull f) (fun i => g (f i)) _ _ _ _ _ _ _
  · intro J j he
    apply fork (fun _ => display) ((z.h.le w).pull j)
    · intro K k hk
      let f := j ∘ k
      simp only [display]
      exact (a.pull f).mixed (z.pull f) (t.pull f) (fun i => g (f i)) _ _ _ _ _ _ _
    · intro K k hk
      simp only [display,bothLong,row_eq]
      exact row.has.pull (j ∘ k)

theorem Has.gapStrip (k : Scale c) (s : Has c l) (w : Has c b) (t : Has c u)
    (g : ∀ i, Gap (b i) (u i) (d i)) (n : ∀ i, (l i).length ≤ (c.g i).n)
    (f : ∀ i, Few (l i)) (h : ∀ i, Small (b i) (u i) (l i))
    (m : ∀ i, Mode (b i) (u i) (d i) (l i))
    (p : ∀ i, Universal.area (l i) ≤ 3*d i^2/2) :
    Has c fun i => (Alg.gapStrip (c.g i).m (c.g i).n (l i) (g i) (n i) (f i)
      (h i) (m i) (p i)).val.output.data := by
  have len := k.size n
  let a := (c.each b l).input
  have z := s.all len w (fun i x => b i < x.h) (a.fst.lt a.snd.h)
  have q := s.all len w (fun i x => x.h ≤ b i) (a.snd.h.le a.fst)
  simp only [Alg.gapStrip]
  apply fork (fun _ => showJob) z
  · intro J j e
    simp only [showJob,bothLong,row_eq]
    exact (s.row len).has.pull j
  · intro J j e
    apply fork (fun _ => showJob) (q.pull j)
    · intro K r h'
      let v := j ∘ r
      simp only [showJob]
      exact Has.exactStrip (k.pull v) (s.pull v) (w.pull v) (t.pull v) _ _ _ _ _ _
    · intro K r h'
      let v := j ∘ r
      have L := t.min (c.two.mul w)
      simp only [showJob]
      refine Draw.has (Draw.swap (Draw.ofPlan ?_ (len.pull v)))
      exact Has.exactStrip (k.pull v) (s.pull v) (L.pull v) (w.pull v) _ _ _ _ _ _

end Universal.RAM
