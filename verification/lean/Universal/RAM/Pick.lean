import Universal.RAM.Try

/-! # Testing the target and half the target -/

noncomputable section
namespace Universal.RAM
open Alg
variable {l a r : Tiles} {L : ℝ}

def readPick (p : Pick l L) := (p.a,p.r)
def full (l : Tiles) (L : ℝ) := parts l fun p => L ≤ p.area
def half (l : Tiles) (L : ℝ) := parts (full l L).no fun p => L/2 ≤ p.area

theorem two_eq (hL : 0 < L) (h : L ≤ area a)
    (lo : ∀ p ∈ a, L/2 ≤ p.area) (hi : ∀ p ∈ a, p.area < L) (perm : (a ++ r).Perm l) :
    readPick (pickTwo L a r hL h lo hi perm) = (a.take 2,a.drop 2 ++ r) := by
  match a with
  | [] => simp at h;linarith
  | [p] => have := hi p (by simp);simp at h;linarith
  | _ :: _ :: _ => rfl

theorem one_eq (hL : 0 < L) (hl : L ≤ area l) {p : Tile} {t : Tiles}
    (e : (full l L).yes = p :: t) :
    readPick (pick l L hL hl) = ([p],t ++ (full l L).no) := by
  rw [pick]
  dsimp only
  split
  · rename_i x s h
    obtain ⟨rfl,rfl⟩ := List.cons.inj (e.symm.trans h)
    rfl
  · rename_i h
    cases e.symm.trans h

theorem pick_two_eq (hL : 0 < L) (hl : L ≤ area l)
    (e : (full l L).yes = []) (h : L ≤ area (half l L).yes) :
    readPick (pick l L hL hl) =
    ((half l L).yes.take 2,(half l L).yes.drop 2 ++ (half l L).no) := by
  rw [pick]
  dsimp only
  split
  · rename_i g
    cases e.symm.trans g
  · erw [dite_eq_left h]
    exact two_eq ..

theorem pick_fill_eq (hL : 0 < L) (hl : L ≤ area l)
    (e : (full l L).yes = []) (h : ¬L ≤ area (half l L).yes) :
    readPick (pick l L hL hl) =
    let r := fillTo (half l L).no (L-area (half l L).yes) (sub_nonneg.mpr (lt_of_not_ge h).le)
    ((half l L).yes ++ r.used,r.rest) := by
  rw [pick]
  dsimp only
  split
  · rename_i g
    cases e.symm.trans g
  · erw [dite_eq_right h]
    rfl

theorem Has.pick {I A : Type} {c : Ctx I A} {l : I → Tiles} {L : I → ℝ}
    (s : Has c l) (n : Size c l) (v : Has c L) (h : ∀ i, 0 < L i)
    (u : ∀ i, L i ≤ Universal.area (l i)) :
    Has c fun i => readPick (Alg.pick (l i) (L i) (h i) (u i)) := by
  let d := (c.each L l).input
  let f := fun i (p : Tile) => L i ≤ p.area
  have a := s.parts n v f (d.fst.le d.snd.areaT)
  obtain ⟨ny,nn⟩ := n.ofParts f
  let w := c.each L (fun i => (full (l i) (L i)).no)
  let g := fun i (p : Tile) => L i/2 ≤ p.area
  have b := a.snd.parts nn v g ((w.input.fst.div w.two).le w.input.snd.areaT)
  obtain ⟨my,mn⟩ := nn.ofParts g
  have t := b.fst.area my
  apply a.fst.byList
  · intro J j e
    apply ((v.le t).pull j).byTest
    · intro K k hk
      have q := b.fst.cut (c.nat 2) my
      have m := my.le (r := fun i => (RAM.half (l i) (L i)).yes.drop 2) fun _ => by
        rw [List.length_drop];exact Nat.sub_le _ _
      apply ((q.fst.pair (q.snd.cat b.snd m)).pull (j ∘ k)).congr
      intro i
      exact (pick_two_eq _ _ (e _) (hk i)).symm
    · intro K k hk
      let r := j ∘ k
      have x := (b.snd.pull r).fill (mn.pull r) ((v.sub t).pull r)
        (fun i => sub_nonneg.mpr (lt_of_not_ge (hk i)).le)
      apply (((b.fst.pull r).cat x.fst (my.pull r)).pair x.snd).congr
      intro i
      exact (pick_fill_eq _ _ (e _) (hk i)).symm
  · intro J j p t e hp ht
    have m : Size (c.pull j) t := (ny.pull j).le fun i => by
      have g := congrArg List.length (e i)
      rw [List.length_cons] at g
      exact Nat.le_of_succ_le g.ge
    exact (hp.single.pair (ht.cat (a.snd.pull j) m)).congr fun i => (one_eq _ _ (e i)).symm

end Universal.RAM
