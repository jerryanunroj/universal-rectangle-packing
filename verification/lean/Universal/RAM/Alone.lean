import Universal.RAM.Top

/-! # The short base with an empty large group -/

noncomputable section
namespace Universal.RAM
open Alg

variable {I X : Type} {c : Ctx I X} {P A : I → Tiles} {S : I → Tile}

theorem Has.aloneTurn (k : Scale c) (p : Has c P) (s : Has c S) (a : Has c A)
    (g : ∀ i, Grid (c.g i).m (c.g i).n) (v : ∀ i, Short (P i) (S i) (A i) [])
    (len : ∀ i, (P i).length+(A i).length ≤ (c.g i).n)
    (h : ∀ i, H-(S i).h < Universal.block (P i) (W-(S i).w)) :
    Has c fun i => (Alg.aloneTurn (g i) (v i) (len i) (h i)).val.output.data := by
  have n : Size c P := k.size fun i => (Nat.le_add_right _ _).trans (len i)
  have m : Size c A := k.size fun i => (Nat.le_add_left _ _).trans (len i)
  let f := fun i => Alg.slice (P i) (W-(S i).w)
  have z := p.slice n (c.W.sub s.w)
  obtain ⟨na,nb⟩ := n.parts fun i => (f i).perm
  have x := z.fst.width na
  have t := z.snd.partition nb (c.W.sub x) s.w
  obtain ⟨nu,nr⟩ := nb.partition (fun i => W-Universal.width (f i).a) (fun i => (S i).w)
  have u := t.fst.width nu
  have r := t.snd.width nr
  have wall := (z.fst.cat t.fst na).row (na.cat nu)
  have left := (t.snd.row nr).swap.above s.origin r
  simp only [Alg.aloneTurn,replace_eq,side_eq,above_eq,mono_eq,turned_eq,row_eq,origin_eq,
    turn_a,turn_b]
  refine Draw.has (wall.side (left.above (Draw.ofPlan ?_ m) (r.add s.h)) (x.add u))
  refine Has.roundStrip k a s.h ?_ g ?_ ?_ ?_ ?_ ?_ ?_
  simp only [turn_b]
  exact c.H.sub (r.add s.h)

theorem Has.alone {bot : ∀ i, Plan (A i) (Universal.q (P i)) (S i).h}
    (k : Scale c) (p : Has c P) (s : Has c S) (a : Has c A)
    (gap : Draw c fun i => (bot i).output.data)
    (g : ∀ i, Grid (c.g i).m (c.g i).n) (v : ∀ i, Short (P i) (S i) (A i) [])
    (len : ∀ i, (P i).length+(A i).length ≤ (c.g i).n) :
    Has c fun i => (Alg.alone (g i) (v i) (len i) (bot i)).val.output.data := by
  simp only [Alg.alone]
  apply dispatch (fun _ => display) (fun _ => showJob)
  · exact Has.singleTest (g := bot) k p c.H c.W s.turn.single s.w gap _ _ _ _ _ _ _ _
  · intro J j x e b
    exact b
  · intro J j err eq
    simp only [showJob]
    exact Has.aloneTurn (k.pull j) (p.pull j) (s.pull j) (a.pull j)
      (fun i => g (j i)) (fun i => v (j i)) (fun i => len (j i)) _

end Universal.RAM
