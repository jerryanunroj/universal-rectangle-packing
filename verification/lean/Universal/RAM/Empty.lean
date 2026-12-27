import Universal.RAM.Finish

/-! # Testing the two small groups when the large group is empty -/

noncomputable section
namespace Universal.RAM
open Alg

variable {I X : Type} {c : Ctx I X} {P T R A B U V : I → Tiles} {S F : I → Tile}
  {L d : I → ℝ} {half : ∀ i, Plan (A i) (gap (P i)/2) (S i).h}
  {whole : ∀ i, Plan (B i) (gap (P i)) (S i).h}

theorem Has.larger {v : ∀ i, Plan (U i) (gap (P i)) (S i).h}
    (k : Scale c) (p : Has c P) (s : Has c S) (f : Has c F)
    (l : Has c L) (a : Has c U) (b : Has c V)
    (hv : Draw c fun i => (v i).output.data)
    (ha : Draw c fun i => (half i).output.data)
    (hb : Draw c fun i => (whole i).output.data)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) W H (c.g i).n)
    (w : ∀ i, Groups (P i) (S i) (T i) (F i) (R i) (d i) (A i) (B i) [])
    (j : ∀ i, Pivot (P i) (S i) (F i) (L i))
    (hs : ∀ i, F i = S i)
    (pm : ∀ i, (U i ++ V i).Perm (R i))
    (sm : ∀ i, Small (gap (P i)) (S i).h (U i))
    (paid : ∀ i, d i^2/2 < Universal.area (U i)) :
    Has c fun i => (Alg.larger (g i) (u i) (w i) (j i) (hs i) (pm i) (sm i) (v i)
      (paid i) (half i) (whole i)).val.output.data := by
  simp only [Alg.larger]
  apply dispatch (fun _ => display) (fun _ => showJob)
  · exact Has.tryFlat (bot := v) k p s f c.W c.H a (f.cons b) hv g u _ sm
  · intro J r x e h
    exact h
  · intro J r e he
    simp only [showJob]
    apply Has.finish (k.pull r)
    · exact p.pull r
    · exact f.pull r
    · exact (c.pull r).nil
    · exact l.pull r
    · exact ha.pull r
    · exact hb.pull r

theorem Has.allowance (p : Has c P) (n : Size c P) (s : Has c S) (f : Has c F) :
    Has c fun i => Universal.allowance (P i) (S i) (F i) :=
  (p.eta n s f c.W c.H).sub ((s.h.sub f.h).mul (c.W.sub (p.width n)))

theorem Scale.long (k : Scale c)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) W H (c.g i).n)
    (v : ∀ i, Long (P i) (S i) (T i) (F i) (R i) (d i)) :
    Size c P ∧ Size c R := by
  refine ⟨k.size ?_,k.size ?_⟩ <;> intro i <;> have := (u i).size
  · omega
  · have h := (v i).perm.length_eq
    simp only [List.length_cons] at h
    omega

theorem Has.noLarge (k : Scale c) (p : Has c P) (s : Has c S) (f : Has c F)
    (l : Has c L) (a : Has c A) (b : Has c B)
    (ha : Draw c fun i => (half i).output.data)
    (hb : Draw c fun i => (whole i).output.data)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) W H (c.g i).n)
    (w : ∀ i, Groups (P i) (S i) (T i) (F i) (R i) (d i) (A i) (B i) [])
    (j : ∀ i, Pivot (P i) (S i) (F i) (L i)) :
    Has c fun i => (Alg.empty (g i) (u i) (w i) (j i) (half i) (whole i)).val.output.data := by
  obtain ⟨np,nr⟩ := k.long u fun i => (w i).toLong
  have nab := (nr.parts fun i => (w i).parts).1
  have na : Size c A := nab.le fun _ => by simp
  have nb : Size c B := nab.le fun _ => by simp
  have z := a.cat b na
  simp only [Alg.empty]
  apply fork (fun _ => showJob) ((z.area nab).le (p.allowance np s f))
  · intro J r e
    simp only [showJob]
    apply dispatchNo (fun _ => display) (fun _ => display)
    · refine Has.singleTest (k.pull r) (p.pull r) (c.W.pull r) (c.H.pull r)
        (f.turn.single.pull r) (f.w.pull r) (Draw.ofPlan ?_ (nab.pull r)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exact Has.gapPlan (k.pull r) (p.pull r) (s.pull r) (c.W.pull r) (z.pull r)
        (fun i => g (r i)) (fun i => u (r i)) _ _ _
    · intro K t y he h
      exact h
  · intro J r e
    simp only [showJob]
    apply fork (fun _ => showJob) (((b.area nb).le (a.area na)).pull r)
    · intro K t h
      let m := r ∘ t
      simp only [showJob]
      apply Has.larger (k.pull m)
      · exact p.pull m
      · exact s.pull m
      · exact f.pull m
      · exact l.pull m
      · exact a.pull m
      · exact b.pull m
      · exact ha.pull m
      · exact ha.pull m
      · exact hb.pull m
    · intro K t h
      let m := r ∘ t
      simp only [showJob]
      apply Has.larger (k.pull m)
      · exact p.pull m
      · exact s.pull m
      · exact f.pull m
      · exact l.pull m
      · exact b.pull m
      · exact a.pull m
      · exact hb.pull m
      · exact ha.pull m
      · exact hb.pull m

end Universal.RAM
