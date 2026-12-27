import Universal.RAM.Column

/-! # The two stacks and the choice of space for the small groups -/

noncomputable section
namespace Universal.RAM
open Alg

section
variable {P N R G A B : Tiles} {Z a L g x y : ℝ}

def topRow (N : Tiles) (w : ℝ) :=
  flipBoth (rotate (row (bands (flat N) ((flat N).map Tile.h)).data)) w H
def loRow (R : Tiles) (hi : Plot) := rotate (row (bands R (hi.map Place.x)).data)

theorem opposing_eq (m : Model) (n : ℕ)
    (sub : ∀ x, block R x ≤ block P x)
    (ha : span P N Z < a) (small : ∀ p ∈ N, span P N Z < p.w ∧ p.w ≤ Z)
    (left : ∀ p ∈ N, L + p.w ≤ Z+a)
    (hw : ∀ p ∈ R, p.h ≤ Z+a) (hh : width R ≤ H)
    (low : Plan G L (H-width R)) (hl : L ≤ Z+a)
    (hs : Few N) (hn : N.length ≤ n) (hr : R.length ≤ n) :
    (opposing m n R N Z a L sub ha small left hw hh low hl hs hn hr).val.output.data =
      loRow R (topRow N (Z+a)) ++ shift low.output.data 0 (width R) ++ topRow N (Z+a) := by
  let b := bands (flat N) ((flat N).map Tile.h)
  let t := slideTop b sub ha small left
  have e : t.data = topRow N (Z+a) :=
    congrArg (fun s => flipBoth (rotate s) (Z+a) H) (sortedRow_eq b)
  let u := Alg.lower (t.data.map Place.x) hw hh
  have f : u.data = loRow R t.data :=
    congrArg rotate (tierBands_eq _ _ hw)
  rw [← e,← f]
  rfl

def lowHigh (a : Allocation A B L x y) := (a.low.output.data,a.high.output.data)
def assign (g x y : ℝ) (a b : Plot) :=
  if x ≤ y then
    if g/2 ≤ x then (a,b) else ([],above a b (g/2))
  else if g/2 ≤ y then (b,a) else (above a b (g/2),[])

theorem alloc_eq (hg : 0 ≤ g) (hA : Plan A L (g/2)) (hB : Plan B L g) (hxy : 2*g ≤ x+y) :
    lowHigh (allocate hg hA hB hxy) = assign g x y hA.output.data hB.output.data := by
  unfold allocate assign
  split_ifs <;> rfl

theorem assign_length (g x y : ℝ) (a b : Plot) :
    (assign g x y a b).1.length + (assign g x y a b).2.length = a.length+b.length := by
  unfold assign
  split_ifs <;> simp [above,side,shift,rotate,add_comm]

theorem top_len (N : Tiles) (w : ℝ) : (topRow N w).length = N.length := by
  simp only [topRow,flipBoth,rotate,row,List.length_map,positions_len,bands_len,flat]

end

variable {I X : Type} {c : Ctx I X} {P N R G : I → Tiles}
    {Z a L g x y : I → ℝ} {u v : I → Plot}

theorem Has.assign (z : Has c g) (p : Has c x) (q : Has c y)
    (s : Draw c u) (t : Draw c v) :
    Has c fun i => RAM.assign (g i) (x i) (y i) (u i) (v i) := by
  have w := z.div c.two
  have r := (s.above t w).has
  exact (p.le q).ite ((w.le p).ite (s.has.pair t.has) (c.nil.pair r))
    ((w.le q).ite (t.has.pair s.has) (r.pair c.nil))

theorem Draw.assign (z : Has c g) (p : Has c x) (q : Has c y)
    (s : Draw c u) (t : Draw c v) :
    Draw c (fun i => (RAM.assign (g i) (x i) (y i) (u i) (v i)).1) ∧
      Draw c (fun i => (RAM.assign (g i) (x i) (y i) (u i) (v i)).2) := by
  have w := Has.assign z p q s t
  have b := s.len.len.add t.len.len
  exact ⟨⟨w.fst,b.le fun _ => (Nat.le_add_right _ _).trans (assign_length ..).le⟩,
    w.snd,b.le fun _ => (Nat.le_add_left _ _).trans (assign_length ..).le⟩

theorem Has.opposing {low : ∀ i, Plan (G i) (L i) (H-Universal.width (R i))}
    (sc : Scale c) (b : Has c R) (t : Has c N) (z : Has c fun i => Z i+a i)
    (bot : Draw c fun i => (low i).output.data)
    (sub : ∀ i x, Universal.block (R i) x ≤ Universal.block (P i) x)
    (ha : ∀ i, span (P i) (N i) (Z i) < a i)
    (sm : ∀ i, ∀ p ∈ N i, span (P i) (N i) (Z i) < p.w ∧ p.w ≤ Z i)
    (left : ∀ i, ∀ p ∈ N i, L i + p.w ≤ Z i+a i)
    (hw : ∀ i, ∀ p ∈ R i, p.h ≤ Z i+a i) (hh : ∀ i, Universal.width (R i) ≤ H)
    (hl : ∀ i, L i ≤ Z i+a i) (hs : ∀ i, Few (N i))
    (hn : ∀ i, (N i).length ≤ (c.g i).n) (hr : ∀ i, (R i).length ≤ (c.g i).n) :
    Has c fun i => (Alg.opposing (c.g i).m (c.g i).n (R i) (N i) (Z i) (a i) (L i)
      (sub i) (ha i) (sm i) (left i) (hw i) (hh i) (low i) (hl i)
      (hs i) (hn i) (hr i)).val.output.data := by
  have nr := sc.size hr
  have n := sc.size hn
  have r := (t.flat n).sortHeights fun i => (List.length_map _).trans_le (hs i)
  have u : Draw c (fun i => topRow (N i) (Z i+a i)) :=
    (r.row (n.flat.bands _)).swap.reflect z c.H
  have f := u.has.simple u.len Place.x (c.each _ _).input.snd.x
  have k := b.bands nr f limit fun i => by rw [List.length_map,top_len];exact hs i
  have v := (k.row (nr.bands _)).swap
  exact ((v.cat (bot.move c.zero (b.width nr))).cat u).has.congr fun _ =>
    (opposing_eq _ _ _ _ _ _ _ _ _ _ _ _ _).symm

end Universal.RAM
