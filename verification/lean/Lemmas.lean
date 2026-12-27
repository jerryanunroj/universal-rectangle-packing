import Universal.Projection
import Universal.OrderedSlide
import Universal.Columns
import Universal.Wide
import Universal.Retry
import Universal.CutTime
import Universal.FirstBlock

/-! # The fourteen lemmas of the paper

The conclusions below use local data, never a hypothetical counterexample
to the packing theorem. An input list counts occurrences. Tile.w is the
short side in the original upright list. Tile.h is its long side. A flat
list has the sides exchanged. In a trial, w and h of a Tile are the
actual width and height in that trial. A shelf failure is Crash. Its
step records a maximal fitting prefix and the next leader.

Sections 3–5 use P for the standing row, S for the overflow, F for the
first flat leader and T for the pieces after S. In Section 5, A is the
list of small pieces. In Section 6, A and B are the two small groups,
N is the upper stack, L is the pivot length and d is the paper's λ.
The paper's excess width d in that section is written dist P.
-/

noncomputable section
open Set Real
namespace Universal.Lemmas
variable {P T Q R A B N a r : Tiles} {S F p t k : Tile} {L m u b z d D : ℝ}

/-- Lemma 1. Common band in a strip without vertical walls. -/
theorem lemma1 (g : Pose) {s l r : ℝ} (hs : 0 < s) (hd : d < 2*s)
    (strip : ∀ v ∈ g.body s s, v.2 ∈ Icc 0 d)
    (proj : Prod.fst '' g.body s s = Icc l r) :
    (∀ y ∈ Icc (d-s) s, ∀ x ∈ Icc (r-s) (l+s), (x,y) ∈ g.body s s) ∧
    (∃ y ∈ Icc (d-s) s, ∃ x x' : ℝ, min s (2*(1+sqrt 2)*s-2*d) ≤ x'-x ∧
      ∀ v ∈ Icc x x', (v,y) ∈ g.body s s) :=
  g.common_band hs hd strip proj

/-- Lemma 2. Basic price, excess above the first shelf bottom and the
extra credit for a retained piece of width u. -/
theorem lemma2 (fail : Crash P b u (D-p.h) p.w r) (hw : p.w ≤ u) (hb : u < b)
    (hp : ∀ q ∈ P, u ≤ q.h) :
    let μ := width P*u+p.w*p.h+(b-u)*(D-p.h-u)
    let total := area P + area (p :: r)
    μ < total ∧ (p.h < D-u →
      μ+excess P (D-p.h) < total ∧
      ∀ q ∈ p :: r, q.w = u → μ+excess P (D-p.h)+(u-p.w)*q.h < total) := by
  refine ⟨shelf_bound fail hw hb hp,?_⟩
  intro h
  have hz : u < D-p.h := by linarith only [h]
  exact ⟨shelf_above fail hw hz hp,fun q hq h' =>
    shelf_refined fail hw hz hp ⟨q,hq,h',rfl⟩⟩

/-- Lemma 3. The comparison is strict whenever a positive width was kept. -/
theorem lemma3 (h : m < L) (kept : Kept L a) (r : Tiles) :
    let c := L-m
    let x := width a
    let E := excess (a ++ r) m
    (c ≤ x → c^2/2 < E) ∧
    (x < c → c*x-x^2/2 ≤ E ∧ (0 < x → c*x-x^2/2 < E)) := by
  dsimp only
  rw [excess_append]
  constructor
  · intro h'
    linarith only [kept.reach h h',excess_nn r m]
  intro h'
  exact ⟨by linarith only [kept.triangle h',excess_nn r m],
    fun hx => by linarith only [kept.strict_triangle hx h',excess_nn r m]⟩

/-- Lemma 4. Selected records the three possible outcomes of the
selection rule. The two lists separately and their union have exactly
the three alternative hypotheses below. -/
theorem lemma4 (h : Small b u a) (hd : 0 < d) (low : sqrt 2*d ≤ b) (high : b+d ≤ u) :
    (Selected (d^2) a → ((∀ p ∈ a, b < p.h) ∨ (∀ p ∈ a, p.h ≤ b) ∨
        3*d ≤ min u (2*b)) → Fits a b u) ∧
    (area a ≤ d^2 → Fits a b u ∧ ((∀ p ∈ a, b < p.h) → Fits a (b/2) u)) := by
  change W*d ≤ b at low
  have sq := pow_le_pow_left₀ (mul_pos Wpos hd).le low 2
  rw [mul_pow,Wsq] at sq
  have g : Gap b u d := ⟨hd,(mul_pos Wpos hd).trans_le low,sq,high⟩
  refine ⟨?_,fun h' => ⟨g.small_fit h h',g.half_fit h h'⟩⟩
  intro s e
  rw [le_min_iff] at e
  exact g.fit h e s

/-- Lemma 5. The second alternative partitions the whole tail.
Short contains the packing of A and the sharpened bound on its area.
RepeatTest includes a successful shelf packing of the rest. -/
theorem lemma5 (i : Start P S T) (f : Leader S T F) (perm : (F :: R).Perm (S :: T))
    (fail : Crash P H S.h (W-F.w) F.h (flat R)) :
    α < S.h ∧ S.h < W/2 ∧ δ < q P ∧ S.h-q P < Δ+e/α ∧ S.h-q P < 4*Δ/3 ∧
      (RepeatTest P S T F H W ∨ ∃ A N, (A ++ N).Perm T ∧ Short P S A N) :=
  short_after_failure i f perm fail

/-- Lemma 6. The preceding pieces all fit on the first shelf. The
last starts the second shelf and fails there. -/
theorem lemma6 (i : Least P S A t R) (perm : a.Perm R)
    (failed : Crash P H S.h (W-S.h) S.w (a ++ [t.turn])) :
    block P (W-S.h)+S.w+width a ≤ H ∧ H < block P (W-S.h)+S.w+width a+t.h ∧
      (W-S.h-t.w < S.h ∨ H < block P (W-S.h-t.w)+t.h) := by
  obtain ⟨x,y,h⟩ := i.last_leads perm failed
  exact ⟨x,y,h.empty⟩

/-- Lemma 7. The list of large pieces is t :: R. The final difference
of areas is the sum of kᵢ(vᵢ-t). -/
theorem lemma7 (i : Tests P S A t R) :
    t.w * max (S.h + width (t :: R) - H) 0 +
      (S.h-t.h)*depth S.h t.w + (area (t :: R) - width (t :: R)*t.w) ≤ pool S.h ∧
    Y S.h < 2*t.w ∧ (t :: R).length ≤ 2 := by
  refine ⟨i.two_heights,i.twice,?_⟩
  match R with
  | [] | [_] => simp
  | _ :: _ :: _ => exact i.at_most_two.elim

/-- Lemma 8. Stand the overflow and both remaining pieces in a
single column. Turn the row to the left of the column. We give
the exact raised level, the original-order cut and a packing. -/
theorem lemma8 (i : Tests P S A t [k]) (order : Desc Tile.h P) :
    let L := W-max S.w (t.w+k.w)
    let m := S.h+depth S.h t.w
    t.h < H-S.h ∧ k.h < H-S.h ∧ m < L ∧ excess P m < (L-m)^2/2 ∧
    (∃ a r, P = a ++ r ∧ Kept L a ∧ width a < L-m ∧
      ∀ p ∈ r, p.h ≤ L-width a) ∧ Fits (P ++ S :: (A ++ [t,k])) W H := by
  let L := W-max S.w (t.w+k.w)
  obtain ⟨hi,cap⟩ := i.enough
  obtain ⟨a,r,eq,kept,across⟩ := turning L order
  have lim := (lemma3 (L := L) hi kept r).1
  rw [← eq] at lim
  exact ⟨i.lengths.1,i.lengths.2,hi,i.raised,
    ⟨a,r,eq,kept,lt_of_not_ge (fun h => not_lt.mpr cap (lim h)),across⟩,i.placement⟩

/-- Lemma 9. Here B and R contain the actual lower pieces, already
turned. The stack order and coordinates are specified by opposed. -/
theorem lemma9 (bo : Desc Tile.w B) (no : Desc Tile.w N) (sub : R.Sublist B)
    (small : ∀ p ∈ N, span (flat B) N z < p.w ∧ p.w ≤ z)
    (ha : span (flat B) N z < d) (hw : ∀ p ∈ R, p.w ≤ z+d) (hh : height R ≤ H) :
    let v := opposed R N (z+d)
    v.map Place.toTile = R ++ N ∧ v.Pairwise Apart ∧ ∀ x ∈ v, Box 0 0 (z+d) H x :=
  slide_ordered bo no sub small ha hw hh

/-- Lemma 10. The two lengths, starting just from the initial test. -/
theorem lemma10 (i : Start P S T) (wide : H < width P) (f : Leader S T F)
    (perm : (F :: R).Perm (S :: T)) (fail : Crash P W S.h (Z F) F.h (flat R)) :
    0 < Z F-S.h ∧ 2*dist P < Δ ∧ eta P S F W H ≤ (gap P)^2/2 ∧
    ∃ v : ℝ, 0 < v ∧ v^2 = eta P S F W H - (S.h-F.h)*gap P ∧
      sqrt 2*v ≤ gap P-(S.h-F.w) ∧ v ≤ F.w-Δ := by
  obtain ⟨l,g⟩ := long_after_failure i wide f perm fail
  refine ⟨sub_pos.mpr g.uh,g.twice_dist,g.cap,l,g.dp,g.root,?_,g.height_bound⟩
  have a : 0 < gap P-(S.h-F.w) := g.dp.trans g.length
  have e : (W*l)^2 = 2*l^2 := by rw [mul_pow,Wsq]
  change W*l ≤ _
  nlinarith only [a,e,g.square]

/-- Lemma 11. A direct placement in the three columns. -/
theorem lemma11 (i : Groups P S T F R d A B N) (j : Pivot P S F L)
    (pos : 0 < W-L-Z F) (short : span P N (Z F) < gap P)
    (cap : excess P (Z F) + span P N (Z F)^2 ≤ (W-L-Z F)^2/2) :
    Fits (P ++ S :: T) W H :=
  i.placement j ⟨pos,short,cap⟩

/-- Lemma 12. With multiplicities, the very first block accounts
for every piece of the upper stack, including the second leader
if large. No subsequent piece has height greater than the gap. -/
theorem lemma12 (i : Groups P S T F R d A B N) (perm : Q.Perm R)
    (crash : Crash P W S.h (Z F) F.h (flat Q)) :
    ∃ a n r, flat Q = a ++ n :: r ∧ block P (Z F)+F.h+width a ≤ W ∧
      W < block P (Z F)+F.h+width a+n.w ∧ Crash P W S.h (Z F-n.h) n.w r ∧
      (∀ p ∈ r, p.h ≤ gap P) ∧ ((a ++ [n]).filter (inStack P)).Perm (flat N) :=
  i.trace perm crash

/-- Lemma 13. The width is Lebesgue measure of the actual marked set. -/
theorem lemma13 (i : Groups P S T F R d A B N) (j : Pivot P S F L) (hne : N ≠ []) :
    excess P (Z F) + (S.h-Δ)*(L-S.h) + d*span P N (Z F) ≤ d^2 :=
  i.price_marks j hne

/-- Lemma 14. The input need not be sorted. The program takes linear
time and returns a threshold cut satisfying the triangle inequality.
For sorted input it returns an actual prefix and suffix. -/
theorem lemma14 :
    ∃ (p : RAM.Code (Tiles × ℝ × ℝ) (Tiles × Tiles)) (K : ℕ),
    ∀ (P : Tiles) (L m : ℝ), m < L → excess P m ≤ (L-m)^2/2 →
      ∃ a b k, RAM.Steps (RAM.cfg .arithmetic 0) (RAM.tables (RAM.cfg .arithmetic 0))
        p (P,L,m) (a,b) k 0 ∧ k ≤ K*(P.length+1) ∧ PrefixCut P L m a b :=
  linear_turn

end Universal.Lemmas
