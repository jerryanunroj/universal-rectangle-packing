import Universal.Triangle
import Universal.Shelves
import Universal.Profiles

/-! # Three details of the shelf and triangle arguments

The first statement isolates the part of the refined shelf estimate
that holds even with no retained piece of width u. The last statement
identifies the running sum used by the algorithm with the integral in
the paper. -/

noncomputable section
open MeasureTheory Set
namespace Universal

theorem shelf_above {P l : Tiles} {B D u : ℝ} {p : Tile}
    (h : Crash P B u (D-p.h) p.w l) (hw : p.w ≤ u)
    (hz : u < D-p.h) (hp : ∀ t ∈ P, u ≤ t.h) :
    width P * u + p.w*p.h + (B-u)*(D-p.h-u) + excess P (D-p.h) <
      area P + area (p :: l) := by
  have g := h.pos hw hz
  rw [slack_high _ _ _ hz.le] at g
  rw [area_eq hp,area_cons,Tile.area]
  linarith only [g]

theorem Kept.strict_triangle {a : Tiles} {L m : ℝ}
    (k : Kept L a) (ha : 0 < width a) (hx : width a < L-m) :
    ((L-m)^2 - (L-m-width a)^2)/2 < excess a m := by
  cases a with
  | nil => simp at ha
  | cons p a =>
    have hm := k.tall hx p (by simp)
    rw [Kept] at k
    rw [width_cons] at hx ⊢
    rw [excess_cons,max_eq_left (sub_nonneg.mpr hm.le)]
    have hp := mul_lt_mul_of_pos_left (sub_lt_sub_right k.1 m) p.wp
    linarith only [k.2.triangle (by linarith : width a < L - p.w - m),hp,sq_nonneg p.w]

theorem turn_integral (P : Tiles) (L : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ v in Ioo (0:ℝ) z, block P (L-v)) - z^2/2 =
      Alg.integral P L z - excess P L := by
  have g := (rowAt_cost P (show L-z ≤ L by linarith)).eq
  rw [show rowAt P L (L-z) = (Ioo 0 z).indicator (fun v => block P (L-v)) by
    ext v; simp [rowAt,indicator], integral_indicator measurableSet_Ioo] at g
  rw [g,Alg.integral]
  ring

end Universal
