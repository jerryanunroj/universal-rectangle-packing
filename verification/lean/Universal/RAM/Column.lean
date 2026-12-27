import Universal.RAM.Short

/-! # Choosing a column between two width thresholds -/

noncomputable section
namespace Universal.RAM
open Alg

section
variable {l : Tiles} {d L : ℝ} (h : ∀ p ∈ l, p.w ≤ L) (hd : 0 ≤ d) (hL : 2*d ≤ L)
    (hl : d ≤ width l)
def readRange (a : RangeCut l d L) := (a.a,a.r)
def wideEnough (l : Tiles) (d : ℝ) := parts l fun p => d ≤ p.w

theorem width_one {p : Tile} {t : Tiles} (e : (wideEnough l d).yes = p :: t) :
    readRange (pickWidth h hd hL hl) = ([p],t ++ (wideEnough l d).no) := by
  rw [pickWidth]
  dsimp only
  split
  · rename_i e'
    obtain ⟨rfl,rfl⟩ := List.cons.inj (e.symm.trans e')
    rfl
  · rename_i e'
    cases e.symm.trans e'

theorem width_hit (e : (wideEnough l d).yes = []) (g : d < width l) :
    readRange (pickWidth h hd hL hl) = let k := hit l d hd g
      (k.pre ++ [k.item],k.post) := by
  rw [pickWidth]
  dsimp only
  split
  · rename_i e'
    cases e.symm.trans e'
  · erw [dite_eq_left g];rfl

theorem width_all (e : (wideEnough l d).yes = []) (g : ¬d < width l) :
    readRange (pickWidth h hd hL hl) = (l,[]) := by
  rw [pickWidth]
  dsimp only
  split
  · rename_i e'
    cases e.symm.trans e'
  · erw [dite_eq_right g];rfl
end

variable {I X : Type} {c : Ctx I X} {l : I → Tiles} {d L : I → ℝ}

theorem Has.pickWidth (a : Has c l) (n : Size c l) (z : Has c d)
    (h : ∀ i, ∀ p ∈ l i, p.w ≤ L i)
    (hd : ∀ i, 0 ≤ d i) (hL : ∀ i, 2*d i ≤ L i) (hl : ∀ i, d i ≤ Universal.width (l i)) :
    Has c fun i => readRange (Alg.pickWidth (h i) (hd i) (hL i) (hl i)) := by
  let f := fun i (p : Tile) => d i ≤ p.w
  let b := (c.each d l).input
  have q := a.parts n z f (b.fst.le b.snd.w)
  have ny := (n.ofParts f).1
  apply q.fst.byList
  · intro J j e
    apply ((z.lt (a.width n)).pull j).byTest
    · intro K k g
      let v := j ∘ k
      let t := fun i => Alg.hit (l (v i)) (d (v i)) (hd (v i)) (g i)
      have y := (a.pull v).hit (n.pull v) (z.pull v) (fun i => hd (v i)) g
      have len : Size (c.pull v) (fun i => (t i).pre) := (n.pull v).le fun i => by
        have e := congrArg List.length (t i).seq
        rw [List.length_append] at e
        exact (Nat.le_add_right _ _).trans e.ge
      exact ((y.fst.cat y.snd.fst.single len).pair y.snd.snd).congr fun i =>
        (width_hit _ _ _ _ (e _) (g i)).symm
    · intro K k g
      exact ((a.pair c.nil).pull (j ∘ k)).congr fun i => (width_all _ _ _ _ (e _) (g i)).symm
  · intro J j p t e hp ht
    have m : Size (c.pull j) t := (ny.pull j).le fun i =>
      Nat.le_of_succ_le (congrArg List.length (e i)).ge
    exact (hp.single.pair (ht.cat (q.snd.pull j) m)).congr fun i => (width_one _ _ _ _ (e i)).symm

variable {P T R a r : I → Tiles} {S F : I → Tile}

def readColumn {s : Tiles} {x y : ℝ} (u : Column s x y) := (u.a,u.r)

theorem Has.shorten (p : Has c P) (n : Size c P) (b : Has c r) (x : Has c L)
    (v : ∀ i, Long (P i) (S i) (T i) (F i) (R i) (d i))
    (j : ∀ i, Pivot (P i) (S i) (F i) (L i))
    (pm : ∀ i, (a i ++ r i).Perm (P i)) (h : ∀ i, ∀ q ∈ a i, Z (F i) < q.h) :
    Has c fun i => readColumn (Alg.shorten (v i) (j i) (pm i) (h i)) := by
  have len := (n.parts pm).2
  let g (i : I) := Alg.slice (r i) (L i)
  have t := b.slice len x
  obtain ⟨na,nb⟩ := len.parts fun i => (g i).perm
  have z : Has c (fun i => dist (P i)) := (p.width n).sub c.H
  have all (i : I) : Universal.dist (P i) ≤ Universal.width (g i).b := by
    have he := (j i).left
    rw [← block_perm (pm i),block_append,block_full (l := a i)
      (fun q hq => (j i).high.trans_lt (h i q hq))] at he
    have hw := width_perm (pm i)
    rw [width_append,← width_perm (g i).perm,width_append] at hw
    unfold Universal.dist
    linarith only [he,hw,(g i).width_eq]
  have low (i : I) (q : Tile) (hq : q ∈ (g i).b) : q.w ≤ L i :=
    ((v i).ordered _ ((pm i).mem_iff.mp (List.mem_append_right _
      ((g i).perm.mem_iff.mp (List.mem_append_right _ hq))))).trans ((g i).low _ hq)
  have k := t.snd.pickWidth nb z low (fun i => (v i).dx.le)
    (fun i => by linarith only [(v i).twice_dist,(v i).du,(j i).low]) all
  exact k.fst.pair (t.fst.cat k.snd na)

end Universal.RAM
