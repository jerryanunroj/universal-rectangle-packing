import Universal.RAM.Fill

/-! # The shared procedure for all flat trials -/

noncomputable section
namespace Universal.RAM
open Alg
variable {I A : Type} {c : Ctx I A} {P T a l : I → Tiles} {S F : I → Tile}
  {B D : I → ℝ}

theorem Scale.trial (k : Scale c)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) (B i) (D i) (c.g i).n)
    (pm : ∀ i, (a i ++ l i).Perm (S i :: T i)) :
    Size c P ∧ Size c a ∧ Size c l := by
  have e (i : I) := (pm i).length_eq
  simp only [List.length_append,List.length_cons] at e
  refine ⟨k.size ?_,k.size ?_,k.size ?_⟩ <;> intro i <;>
    have := (u i).size <;> have := e i <;> omega

theorem Has.gapPlan (k : Scale c) (p : Has c P) (s : Has c S) (x : Has c B) (z : Has c a)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) (B i) (D i) (c.g i).n)
    (pm : ∀ i, (a i ++ l i).Perm (S i :: T i))
    (h : ∀ i, Small (B i-Universal.width (P i)) (S i).h (a i))
    (t : ∀ i, Universal.area (a i) ≤ Universal.eta (P i) (S i) (F i) (B i) (D i)+2*ε) :
    Has c fun i => (Trial.gapPlan (g i) (u i) (pm i) (h i) (t i)).val.output.data := by
  have np := (Scale.trial (k := k) u pm).1
  have na := (Scale.trial (k := k) u pm).2.1
  have len (i : I) : (a i).length ≤ (c.g i).n := by
    have := (u i).size
    have he := (pm i).length_eq
    simp only [List.length_append,List.length_cons] at he
    omega
  have ha (i : I) : Universal.area (a i) ≤ 1 := by
    have he := area_perm (pm i)
    rw [area_append,area_cons] at he
    linarith only [(u i).budget,he,area_nn (l i),area_nn (P i)]
  have w (i : I) : 2*(Universal.area (a i)+ε)+(S i).h^2/8 ≤
      (B i-Universal.width (P i))*(S i).h := by
    have h' := t i
    rw [ε] at h' ⊢
    linarith only [h',(u i).margin]
  have v := Has.roundStrip k z s.h (x.sub (p.width np)) g (fun i => (S i).hp)
    (fun i => (u i).side) len ha (fun i q hq => ⟨(h i q hq).1,(h i q hq).2.1⟩) w
  simp only [Trial.gapPlan]
  exact (v.asDraw na).swap.has

theorem Has.tryFlat {bot : ∀ i, Plan (a i) (B i-Universal.width (P i)) (S i).h}
    (k : Scale c) (p : Has c P) (s : Has c S) (f : Has c F)
    (x : Has c B) (y : Has c D) (z : Has c a) (r : Has c l)
    (o : Draw c fun i => (bot i).output.data)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) (B i) (D i) (c.g i).n)
    (pm : ∀ i, (a i ++ l i).Perm (S i :: T i))
    (h : ∀ i, Small (B i-Universal.width (P i)) (S i).h (a i)) :
    Has c fun i => drawing (Trial.tryFlat (g i) (u i) (pm i) (h i) (bot i)).val := by
  obtain ⟨np,na,nl⟩ := Scale.trial (k := k) u pm
  have m (i : I) := (u i).stay (pm i) (h i)
  let v := fun i => (Alg.pull (F i) (l i) (m i)).val
  have b : Has c v := r.remove nl f m
  have n := nl.remove m
  have target := (p.eta np s f x y).add c.eps
  have ax := z.area na
  simp only [Trial.tryFlat]
  apply fork (fun _ => verdictJob) (target.le ax)
  · intro J j he
    simp only [verdictJob,drawing,erase]
    exact (Has.roundFlat (k.pull j) (p.pull j) (s.pull j) (f.pull j) (x.pull j) (y.pull j)
      (b.pull j) (o.pull j) (fun i => g (j i)) (fun i => u (j i)) _ he).some
  · intro J j he
    let d := c.each (fun _ => ()) v
    let pred := fun (_ : I) (p : Tile) => p.w ≤ ε
    have q := b.parts n c.unit pred (d.input.snd.w.le d.eps)
    obtain ⟨ny,nn⟩ := n.ofParts pred
    have pos (i : J) : 0 ≤ Universal.eta (P (j i)) (S (j i)) (F (j i)) (B (j i)) (D (j i)) +
        ε - Universal.area (a (j i)) := sub_nonneg.mpr (lt_of_not_ge (he i)).le
    have t := (q.fst.pull j).fill (ny.pull j) ((target.sub ax).pull j) pos
    obtain ⟨nu,nr⟩ := (ny.pull j).ofFill pos
    have all := (z.pull j).cat t.fst (na.pull j)
    have count := (na.pull j).cat nu
    have rest := t.snd.cat (q.snd.pull j) nr
    simp only [verdictJob]
    apply fork (fun _ => verdictJob) ((target.pull j).le (all.area count))
    · intro K v hv
      simp only [verdictJob,drawing,erase]
      let w := j ∘ v
      apply Has.some
      refine Has.roundFlat (k.pull w) (p.pull w) (s.pull w) (f.pull w)
        (x.pull w) (y.pull w) (rest.pull v) ?_ (fun i => g (w i)) (fun i => u (w i)) ?_ hv
      exact Draw.ofPlan (Has.gapPlan (k.pull w) (p.pull w) (s.pull w) (x.pull w) (all.pull v)
        (fun i => g (w i)) (fun i => u (w i)) _ _ _) (count.pull v)
    · intro K v hv
      simp only [verdictJob]
      let w := j ∘ v
      refine Has.solidFlat (k.pull w) (p.pull w) (s.pull w) (f.pull w)
        (x.pull w) (y.pull w) (q.snd.pull w) ?_ (fun i => u (w i)) ?_ ?_ ?_ ?_
      exact Draw.ofPlan (Has.gapPlan (k.pull w) (p.pull w) (s.pull w) (x.pull w) (all.pull v)
        (fun i => g (w i)) (fun i => u (w i)) _ _ _) (count.pull v)

end Universal.RAM
