import Universal.Short

/-! # A single column for the pair

The only close comparison of constants is between a support line of
a semicircle and the lower bound on H - (u - a) from the gap. -/

noncomputable section
namespace Universal

/-- Measure all lengths in units of Δ. This isolates the close
comparison as 3 + 5√11 < 8√6. Squaring twice reduces it to 99 < 100. -/
theorem arc_constants :
    (3 + Real.sqrt 11)*Δ/2 < H-Δ-e/α := by
  have s₆ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have s₁₁ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)
  have side : (2 + Real.sqrt 6)*Δ = H := by
    have h : Real.sqrt 6*H = 2*W := by
      have eq : (Real.sqrt 6*H)^2 = (2*W)^2 := by
        rw [mul_pow,mul_pow,s₆,Hsq,Wsq]; norm_num
      nlinarith only [eq,Wpos,show 0 < Real.sqrt 6*H from mul_pos (by positivity) Hpos]
    have w : Real.sqrt 6*W = 3*H := by
      linear_combination Real.sqrt 6*(-1/2)*h + (H/2)*s₆
    unfold Δ
    linarith only [h,w]
  have extra : e/α = (Real.sqrt 6-1)*Δ/5 := by
    rw [div_eq_iff apos.ne', e, show α = (1+Real.sqrt 6)*Δ/2 by
      unfold α; linarith only [side, show Δ = W-H from rfl]]
    linear_combination -(Δ^2/10)*s₆
  have r : 3 * Real.sqrt 11 < 10 := by nlinarith only [s₁₁]
  have k : 3 + 5*Real.sqrt 11 < 8*Real.sqrt 6 := by
    nlinarith only [s₁₁,s₆,r, Real.sqrt_nonneg (6:ℝ)]
  linarith only [side,extra,mul_lt_mul_of_pos_right k Dpos]

/-- The support function of the upper semicircle evaluated in
direction (3, √2). Written with √2 absorbed in the second coordinate. -/
theorem semicircle {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ Δ) :
    3*a + Real.sqrt (2*a*(Δ-a)) ≤ (3 + Real.sqrt 11)*Δ/2 := by
  let r := Real.sqrt (2*a*(Δ-a))
  have er : r^2 = 2*a*(Δ-a) :=
    Real.sq_sqrt (mul_nonneg (by linarith only [lo]) (sub_nonneg.mpr hi))
  have h : (3*(a-Δ/2)+r)^2 ≤ (Real.sqrt 11*Δ/2)^2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
    linarith only [er,sq_nonneg (2*(a-Δ/2)-3*r)]
  have t : 3*(a-Δ/2)+r ≤ Real.sqrt 11*Δ/2 := by
    have g := Dpos
    nlinarith only [h,show 0 ≤ Real.sqrt 11*Δ/2 by positivity]
  unfold r at t
  linarith only [t]

theorem Short.near_gap {P A N : Tiles} {S : Tile} (i : Short P S A N) :
    S.h - q P ≤ Δ + e/α := by
  have h : S.h-q P-Δ ≤ e/α := by
    apply (le_div_iff₀ apos).mpr
    linarith only [i.allowance,area_nn A,pool_le S.h]
  linarith only [h]

theorem arc_room {u a : ℝ} (lo : 0 ≤ a) (hi : a ≤ Δ) (gap : u-a ≤ Δ+e/α) :
    2*a*(Δ-a) ≤ (W-u-2*a-Δ)^2 := by
  have b : Real.sqrt (2*a*(Δ-a)) ≤ W-u-2*a-Δ := by
    have t := (semicircle lo hi).trans_lt arc_constants
    linarith only [t,gap,show Δ = W-H from rfl]
  exact (Real.sq_sqrt (mul_nonneg (by linarith only [lo]) (sub_nonneg.mpr hi))).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2)

theorem column_identity (u a m y : ℝ) :
    2*(W*u+2*a^2+(H-a)*y+(W-u-a-m-y)^2/2)-2 =
      (W-a+y)*(a+y-Y u) + 2*(m-Δ)*y + (W-u-2*a-m)^2-2*a*(m-a) := by
  unfold Y Δ
  linarith only [Wsq]

theorem column_price {u a y : ℝ} (lo : 0 ≤ a) (hi : a ≤ W)
    (gap : u-a ≤ Δ+e/α) (hy : 0 ≤ y) (depth : Y u ≤ a+y) :
    1 ≤ W*u+2*a^2+(H-a)*y+(W-u-a-max a Δ-y)^2/2 := by
  have left := mul_nonneg (add_nonneg (sub_nonneg.mpr hi) hy) (sub_nonneg.mpr depth)
  have mid := mul_nonneg (sub_nonneg.mpr (le_max_right a Δ)) hy
  have right : 2*a*(max a Δ-a) ≤ (W-u-2*a-max a Δ)^2 := by
    rcases le_total a Δ with h|h
    · rw [max_eq_right h]
      exact arc_room lo h gap
    · rw [max_eq_left h,sub_self,mul_zero]
      exact sq_nonneg _
  linarith only [column_identity u a (max a Δ) y,left,mid,right]

/-- The width one would like to charge to the triangle is a + m.
Any extra width comes out of the area paid for the overflow. -/
theorem column_change {u a m y s g : ℝ} (hp : g < s) (hg : g < a+m)
    (hd : 0 ≤ W-u-a-m-y) (hu : W-u-a-m-y ≤ u) (pos : 0 < u) (big : a ≤ m) :
    (W-u-a-m-y)^2/2 < (s-g)*u+(W-u-max s (2*a)-y)^2/2 := by
  have t : max s (2*a)-(a+m) < s-g :=
    sub_lt_iff_lt_add.mpr (max_lt (by linarith only [hg]) (by linarith only [hp,big]))
  have l := mul_le_mul_of_nonneg_right t.le hd
  rcases lt_or_eq_of_le hu with h|h
  · linarith only [l,mul_lt_mul_of_pos_left h (sub_pos.mpr hp),
      sq_nonneg (max s (2*a)-(a+m))]
  · linarith only [mul_lt_mul_of_pos_right t (by linarith only [h,pos] :
        0 < W-u-a-m-y),congrArg (fun z => (s-g)*z) h,
      sq_nonneg (max s (2*a)-(a+m))]

end Universal
