import Universal.Tests

/-! # Three additional large pieces are impossible -/

noncomputable section
namespace Universal

theorem three_square (u x : ℝ) :
    W*u+3*x^2+(H-x)*(Y u-x) = 6*(x-H/4+(u-x)/6)^2 +
      C-1/2-(3*H/2-W)*(u-x)-(u-x)^2/6 := by
  unfold Y C
  linarith only [Hsq]

theorem three_ineq {u x : ℝ} (lo : x ≤ u) (hi : u-x ≤ 4*Δ/3) :
    1.003 < W*u+3*x^2+(H-x)*(Y u-x) := by
  rw [three_square]
  have a := mul_le_mul_of_nonneg_left hi (show 0 ≤ 3*H/2-W by linarith only [Hlo,Whi])
  have b := mul_self_le_mul_self (sub_nonneg.mpr lo) hi
  unfold Δ at a b
  linarith only [a,b,sq_nonneg (x-H/4+(u-x)/6),show C = W*H from rfl,Wsq,Hsq,Chi]

variable {P A R : Tiles} {S t k j : Tile}

theorem Tests.at_most_two (i : Tests P S A t (k :: j :: R)) : False := by
  have h : excess P S.h + area (t :: k :: j :: R) + W*S.h < 1 := by
    linarith only [i.paid,pool_id S.h]
  have hk := i.bound k (by simp)
  have hj := i.bound j (by simp)
  have a : t.w^2 ≤ k.area := by
    rw [sq, Tile.area]
    exact mul_le_mul hk.1 (hk.1.trans hk.2.1) t.wn k.wn
  have b : t.w^2 ≤ j.area := by
    rw [sq, Tile.area]
    exact mul_le_mul hj.1 (hj.1.trans hj.2.1) t.wn j.wn
  simp only [area_cons] at h
  have g : W*S.h + 2*t.w^2 + t.w*t.h + (H-t.h)*depth S.h t.w < 1 := by
    rw [Tile.area] at h
    linarith only [a,b,h,area_nn R,i.lower_slice,excess_nn P (S.h+depth S.h t.w)]
  have c := three_ineq (i.tv.trans i.vu) (by linarith only [i.near,i.qt])
  linarith only [c,g,mul_nonneg (sub_nonneg.mpr i.tv) (sub_nonneg.mpr i.shorter.le),
    mul_le_mul_of_nonneg_left (show Y S.h - t.w ≤ depth S.h t.w from le_max_left _ _)
      (sub_nonneg.mpr ((i.tv.trans i.vu).trans i.uh.le))]

end Universal
