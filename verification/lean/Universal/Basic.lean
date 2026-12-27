import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Sort

/-! # Dimensions of the container

All inequalities below are over the reals. The decimal bounds used in the
paper are verified by squaring rational numbers. -/

noncomputable section
namespace Universal

def W : ℝ := Real.sqrt 2
def H : ℝ := 2 / Real.sqrt 3
def C : ℝ := W * H
def Δ : ℝ := W - H
def e : ℝ := Δ ^ 2 / 2
def α : ℝ := H - W / 2
def δ : ℝ := 1 - C / 2

theorem Wpos : 0 < W := by unfold W; positivity
theorem Hpos : 0 < H := by unfold H; positivity
theorem Cpos : 0 < C := mul_pos Wpos Hpos
theorem Wsq : W ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem Hsq : H ^ 2 = 4 / 3 := by
  unfold H
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
theorem Csq : C ^ 2 = 8 / 3 := by
  rw [C, mul_pow, Wsq, Hsq]
  norm_num
theorem C_eq : C = Real.sqrt (8 / 3) :=
  (Real.sqrt_eq_iff_mul_self_eq_of_pos Cpos).mpr (by rw [← sq, Csq]) |>.symm

theorem Wlo : (1.41421356 : ℝ) < W := by nlinarith only [Wpos, Wsq]
theorem Whi : W < (1.41421357 : ℝ) := by nlinarith only [Wpos, Wsq]
theorem Hlo : (1.15470053 : ℝ) < H := by nlinarith only [Hpos, Hsq]
theorem Hhi : H < (1.15470054 : ℝ) := by nlinarith only [Hpos, Hsq]
theorem Clo : (1.63299316 : ℝ) < C := by nlinarith only [Cpos, Csq]
theorem Chi : C < (1.63299317 : ℝ) := by nlinarith only [Cpos, Csq]
theorem Hgt : 1 < H := by linarith only [Hlo]
theorem HW : H < W := by linarith only [Hhi, Wlo]
theorem Dpos : 0 < Δ := sub_pos.mpr HW
theorem apos : 0 < α := by unfold α; linarith only [Whi, Hlo]
theorem dpos : 0 < δ := by unfold δ; linarith only [Chi]
theorem epos : 0 < e := half_pos (sq_pos_of_pos Dpos)
theorem e_eq : e = 5 / 3 - C := by
  unfold e Δ C
  linarith only [Wsq, Hsq]
theorem dsq : δ ^ 2 = e := by
  rw [e_eq, δ]
  linarith only [Csq]
theorem Wδ : W * δ = Δ := by
  unfold δ C Δ
  linear_combination -H/2 * Wsq
theorem d_lt : δ < Δ := by
  unfold δ Δ
  linarith only [Wlo, Hhi, Clo]
theorem a_gap : Δ + δ < α := by
  unfold α δ Δ
  linarith only [Hlo, Whi, Clo]

end Universal
