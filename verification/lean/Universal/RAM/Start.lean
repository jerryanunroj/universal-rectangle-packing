import Universal.RAM.Long

/-! # From the first crossing to the two choices of base -/

noncomputable section
namespace Universal.RAM
open Alg

variable {I X : Type} {c : Ctx I X} {P T R : I → Tiles} {S F : I → Tile}
  {d : I → ℝ}

theorem Has.blocked (k : Scale c) (p : Has c P) (s : Has c S) (f : Has c F) (r : Has c R)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) W H (c.g i).n)
    (v : ∀ i, Long (P i) (S i) (T i) (F i) (R i) (d i))
    (bad : ∀ i, W < Universal.block (P i) (Z (F i))+(F i).h) :
    Has c fun i => (Alg.blocked (g i) (u i) (v i) (bad i)).val.output.data := by
  obtain ⟨np,nr⟩ := k.long u v
  have z : Has c (fun i => Z (F i)) := c.H.sub f.w
  have b := p.slice np z
  obtain ⟨na,nb⟩ := np.parts fun i => (Alg.slice (P i) (Z (F i))).perm
  have w := c.W.sub s.h
  have base := b.snd.row nb
  simp only [Alg.blocked,replace_eq,side_eq,above_eq,swap_eq,origin_eq]
  refine Draw.has ((Draw.ofPlan ?_ na).side
    (f.origin.swap.above ?_ f.w) w)
  · exact Has.turnBox k b.fst w z _ _ _ _ _ _
  · conv =>
      enter [2,i]
      erw [side_eq]
      simp only [row_eq]
      enter [2]
      erw [mono_eq]
    refine base.side (Draw.ofPlan ?_ nr) (b.snd.width nb)
    exact Has.gapPlan k p s c.W r g u _ _ _

theorem Has.afterLong (k : Scale c) (p : Has c P) (s : Has c S) (r : Has c T) (f : Has c F)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) W H (c.g i).n)
    (wide : ∀ i, H < Universal.width (P i))
    (failed : ∀ i, Failure (P i) (S i) (T i) (F i) W H []) :
    Has c fun i => (Alg.afterLong (g i) (u i) (wide i) (failed i)).val.output.data := by
  have np : Size c P := k.size fun i => by have := (u i).size;omega
  have m : Size c T := k.size fun i => by have := (u i).size;omega
  have rest := (s.cons r).remove (m.cons S) f fun i => (u i).lead.mem
  have b := (p.block np (c.H.sub f.w)).add f.h
  simp only [Alg.afterLong]
  apply fork (fun _ => showJob) (c.W.lt b)
  · intro J j h
    simp only [showJob]
    exact Has.blocked (k.pull j) (p.pull j) (s.pull j) (f.pull j) (rest.pull j)
      (fun i => g (j i)) (fun i => u (j i)) _ h
  · intro J j h
    simp only [showJob]
    exact Has.divide (k.pull j) (p.pull j) (s.pull j) (f.pull j) (rest.pull j)
      (fun i => g (j i)) (fun i => u (j i)) _ _

theorem Has.startPack (k : Scale c) (p : Has c P) (s : Has c S) (r : Has c T)
    (g : ∀ i, Grid (c.g i).m (c.g i).n) (u : ∀ i, Start (P i) (S i) (T i))
    (len : ∀ i, (P i ++ S i :: T i).length ≤ (c.g i).n) :
    Has c fun i => (Alg.startPack (g i) (u i) (len i)).val.output.data := by
  have np : Size c P := k.size fun i => by have := len i;rw [List.length_append] at this;omega
  have m : Size c (fun i => S i :: T i) := k.size fun i => by
    have := len i;rw [List.length_append] at this;omega
  have t := s.cons r
  have f := (t.best m Tile.w (fun _ q => q.w) (fun _ => List.cons_ne_nil _ _)).fst
  simp only [Alg.startPack]
  apply fork (fun _ => showJob) ((p.width np).le c.H)
  · intro J j e
    apply dispatch (fun _ => display) (fun _ => showJob)
    · apply Has.tryFlat (k.pull j)
      · exact p.pull j
      · exact s.pull j
      · exact f.pull j
      · exact c.H.pull j
      · exact c.W.pull j
      · exact (c.pull j).nil
      · exact t.pull j
      · exact Draw.nil _
    · intro K a x he b
      exact b
    · intro K a h he
      let b := j ∘ a
      simp only [showJob]
      exact Has.afterShort (k.pull b) (p.pull b) (s.pull b) (r.pull b) (f.pull b)
        (fun i => g (b i)) _ h
  · intro J j e
    apply dispatch (fun _ => display) (fun _ => showJob)
    · apply Has.tryFlat (k.pull j)
      · exact p.pull j
      · exact s.pull j
      · exact f.pull j
      · exact c.W.pull j
      · exact c.H.pull j
      · exact (c.pull j).nil
      · exact t.pull j
      · exact Draw.nil _
    · intro K a x he b
      exact b
    · intro K a h he
      let b := j ∘ a
      simp only [showJob]
      exact Has.afterLong (k.pull b) (p.pull b) (s.pull b) (r.pull b) (f.pull b)
        (fun i => g (b i)) _ _ h

end Universal.RAM
