import Universal.Groups

/-! # Comparing the square with the triangle -/

noncomputable section
namespace Universal

def adjusted (P : Tiles) (F : Tile) (v : ℝ) :=
  1 - (W-v)*Z F - v^2 - F.h*(F.w-gap P)

theorem adjusted_start (P : Tiles) (S F : Tile) : adjusted P F S.h = allowance P S F := by
  unfold adjusted allowance eta gap Z
  ring

theorem adjusted_change (P : Tiles) (S F : Tile) (L : ℝ) :
    adjusted P F S.h - adjusted P F L = (S.h-(Z F-L))*(L-S.h) := by
  unfold adjusted
  ring

theorem two_squares (P : Tiles) (F : Tile) (L : ℝ) :
    (W-L-Z F)^2/2 - adjusted P F L =
    3/2*((L-W/3)^2+(F.w-W/3)^2) + dist P*F.w + (F.w-gap P)*(F.h-F.w) := by
  unfold adjusted gap dist Z
  linarith only [Wsq,Hsq]

structure Room (P N : Tiles) (F : Tile) (L : ℝ) : Prop where
  pos : 0 < W-L-Z F
  short : span P N (Z F) < gap P
  cap : excess P (Z F) + span P N (Z F)^2 ≤ (W-L-Z F)^2/2

variable {P T R A B N : Tiles} {S F : Tile} {d L : ℝ}

theorem Pivot.tall (j : Pivot P S F L) (y : ℝ) (h : Z F-L < y) :
    H < block P (Z F-y) := j.past _ (by linarith only [h])

theorem Long.space (i : Long P S T F R d) (L : ℝ) :
    d-(L-S.h) < W-L-Z F := by
  have g := i.length
  unfold gap at g
  unfold Z
  linarith only [g,i.wide]

namespace Groups
variable (i : Groups P S T F R d A B N)
include i

theorem free (j : Pivot P S F L) (p : Tile) (h : p ∈ N) :
    p.w ≤ Z F-L + span P N (Z F) := by
  have hp := i.sizes p h
  exact free_width j.tall h (hp.2.1.trans (hp.2.2.trans i.uh.le)) (sub_nonneg.mpr j.high)

theorem combined (j : Pivot P S F L) (hn : N ≠ []) :
    L-S.h+span P N (Z F) ≤ d := by
  have h : d ≤ S.h-Δ := by linarith only [i.height_bound,i.hu]
  apply le_of_mul_le_mul_left _ i.dp
  linarith only [i.price_marks j hn,excess_nn P (Z F),
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr j.low)]

theorem nonempty_room (j : Pivot P S F L) (hn : N ≠ []) : Room P N F L := by
  let t := span P N (Z F)
  let r := L-S.h
  have h : r+t ≤ d := i.combined j hn
  have ht : 0 ≤ t := span_nn _ _ _
  have hr : 0 ≤ r := sub_nonneg.mpr j.low
  have hg : r ≤ d := by linarith only [h,ht]
  have hs := i.space L
  refine ⟨by linarith only [h,ht,hs],by change t < gap P; linarith only [h,hr,i.dg],?_⟩
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil N hn
  have hl : Δ-(Z F-L)-t ≤ dist P := by
    have hh := i.large p hp
    rw [gap_dist] at hh
    linarith only [hh,show p.w ≤ Z F-L+t from i.free j p hp]
  have hv := adjusted_change P S F L
  rw [adjusted_start,← i.root] at hv
  have he := i.price_marks j hn
  have h₁ : excess P (Z F) + t^2 ≤ adjusted P F L + dist P*r := by
    change excess P (Z F) + (S.h-Δ)*r + d*t ≤ d^2 at he
    change d^2 - adjusted P F L = (S.h-(Z F-L))*r at hv
    linarith only [he,hv,mul_le_mul_of_nonneg_right hl hr,mul_le_mul_of_nonneg_right h ht]
  have h₂ : r ≤ F.w := by linarith only [hg,i.height_bound,Dpos]
  change excess P (Z F) + t^2 ≤ _
  linarith only [h₁,two_squares P F L,sq_nonneg (L-W/3),sq_nonneg (F.w-W/3),
    mul_nonneg (sub_nonneg.mpr i.gh.le) (sub_nonneg.mpr i.hw),
    mul_le_mul_of_nonneg_left h₂ i.dx.le]

omit i in
theorem empty_room (i : Groups P S T F R d A B []) (j : Pivot P S F L)
    (price : excess P (Z F) + (S.h-Δ)*(L-S.h) < d^2/2) : Room P [] F L := by
  have low : d ≤ S.h-Δ := by linarith only [i.height_bound,i.hu]
  have he : excess P (Z F) + d*(L-S.h) < d^2/2 := by
    linarith only [price,mul_le_mul_of_nonneg_right low (sub_nonneg.mpr j.low)]
  have hd : L-S.h ≤ d := by
    apply le_of_mul_le_mul_left _ i.dp
    linarith only [he,excess_nn P (Z F),sq_nonneg d]
  have hs := i.space L
  refine ⟨by linarith only [hd,hs],by rw [span_empty]; exact i.gp,?_⟩
  rw [span_empty]
  linarith only [he,sq_nonneg (L-S.h),mul_self_le_mul_self (sub_nonneg.mpr hd) hs.le]

theorem room (bad : Bad P S T) (j : Pivot P S F L) : Room P N F L := by
  by_cases h : N = []
  · subst N; exact i.empty_room j (i.no_marks bad j)
  exact i.nonempty_room j h

end Groups
end Universal
