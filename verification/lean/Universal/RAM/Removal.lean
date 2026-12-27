import Universal.RAM.Fit

/-! # Removing a group and repeating a shelf trial

The target is the only numerical input from the group certificate.
No radius, extremal witness, or measure of a set is read. -/

noncomputable section
namespace Universal.RAM
open Alg

def readRemoval {P T : Tiles} {S : Tile} {b d : ℝ} {M : Model} {n : ℕ}
    (x : Job M n 5 (Removal P S T b d)) :=
  (x.val.a,x.val.r,x.val.fit.output.data)

variable {I A : Type} {c : Ctx I A} {P T l r : I → Tiles} {S F : I → Tile}
  {B D d : I → ℝ}

theorem Has.removal (k : Scale c) (p : Has c P) (s : Has c S) (x : Has c B)
    (v : Has c l) (w : Has c r)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Group (P i) (S i) (T i) (F i) (B i) (D i) (c.g i).n (d i) (l i))
    (t : Has c fun i => (u i).target)
    (pm : ∀ i, (l i ++ r i).Perm (S i :: T i))
    (e : ∀ i, (u i).target ≤ Universal.area (l i)) :
    Has c fun i => readRemoval (removeGroup (g i) (u i) (pm i) (e i)) := by
  obtain ⟨np,nl,_⟩ := k.trial (fun i => (u i).toTrial) pm
  let a := c.each (fun _ => ()) l
  let f := fun (_ : I) (q : Tile) => ε < q.w
  let m := fun i => Alg.parts (l i) (f i)
  have h := v.parts nl c.unit f (a.eps.lt a.input.snd.w)
  obtain ⟨ny,nn⟩ := nl.ofParts f
  have area := h.fst.area ny
  have b := x.sub (p.width np)
  simp only [removeGroup]
  apply fork (fun _ => readRemoval) (t.le area)
  · intro J j he
    have hL (i : J) : 0 < (u (j i)).target := by
      rw [(u (j i)).eq];exact sq_pos_of_pos (u (j i)).gap.pos
    let y (i : J) := Alg.pick (m (j i)).yes (u (j i)).target (hL i) (he i)
    have chosen : Has (c.pull j) (fun i => readPick (y i)) :=
      (h.fst.pull j).pick (ny.pull j) (t.pull j) hL he
    obtain ⟨_,nr⟩ := (ny.pull j).parts fun i => (y i).perm
    have rest := (chosen.snd.cat (h.snd.pull j) nr).cat (w.pull j) (nr.cat (nn.pull j))
    simp only [readRemoval]
    refine chosen.fst.pair (rest.pair ?_)
    exact Has.fitPick (k.pull j) chosen.fst (b.pull j) (s.h.pull j) (t.pull j)
      (fun i => (u (j i)).eq) (fun i => (u (j i)).gap) _ _ _ _ _
  · intro J j he
    have pos (i : J) : 0 ≤ (u (j i)).target-Universal.area (m (j i)).yes :=
      sub_nonneg.mpr (lt_of_not_ge (he i)).le
    have z := (h.snd.pull j).fill (nn.pull j) ((t.sub area).pull j) pos
    have nr := ((nn.pull j).ofFill pos).2
    have first := (h.fst.pull j).cat z.fst (ny.pull j)
    have last := z.snd.cat (w.pull j) nr
    simp only [readRemoval]
    refine first.pair (last.pair ?_)
    exact Has.gapPlan (k.pull j) (p.pull j) (s.pull j) (x.pull j) first
      (fun i => g (j i)) (fun i => (u (j i)).toTrial) _ _ _

theorem Has.recheck (k : Scale c) (p : Has c P) (s : Has c S) (f : Has c F)
    (x : Has c B) (y : Has c D) (v : Has c l) (w : Has c r)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Group (P i) (S i) (T i) (F i) (B i) (D i) (c.g i).n (d i) (l i))
    (t : Has c fun i => (u i).target)
    (pm : ∀ i, (l i ++ r i).Perm (S i :: T i))
    (e : ∀ i, (u i).target ≤ Universal.area (l i)) :
    Has c fun i => (Alg.recheck (g i) (u i) (pm i) (e i)).val.output.data := by
  let a := fun i => (removeGroup (g i) (u i) (pm i) (e i)).val
  have h := Has.removal k p s x v w g u t pm e
  have n := (k.trial (fun i => (u i).toTrial) (fun i => (a i).perm)).2.1
  have bot : Draw c (fun i => (a i).fit.output.data) := Draw.ofPlan h.snd.snd n
  simp only [Alg.recheck]
  apply dispatchNo (fun _ => display) (fun _ => display)
  · exact Has.tryFlat k p s f x y h.fst h.snd.fst bot g
      (fun i => (u i).toTrial) (fun i => (a i).perm) (fun i => (a i).small)
  · intro J j a e h
    exact h

theorem Has.whole (k : Scale c) (p : Has c P) (s : Has c S) (x : Has c B) (v : Has c l)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Group (P i) (S i) (T i) (F i) (B i) (D i) (c.g i).n (d i) (l i))
    (pm : ∀ i, (l i ++ r i).Perm (S i :: T i))
    (h : ∀ i, Universal.area (l i) ≤ (u i).target) :
    Has c fun i => (Alg.whole (g i) (u i) (pm i) (h i)).val.output.data := by
  simp only [Alg.whole]
  exact Has.gapPlan k p s x v g (fun i => (u i).toTrial) pm _ _

end Universal.RAM
