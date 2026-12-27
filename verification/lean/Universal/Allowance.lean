import Universal.Start

/-! # Area targets and the uniform reserve used for rounding -/

noncomputable section
namespace Universal

variable {P T : Tiles} {S F : Tile} {B D : ℝ}

theorem eta_formula (P : Tiles) (S F : Tile) (base : Base B D) :
    eta P S F B D =
      1-C + S.h*(H-S.h) + gap P*S.h + F.w*(B-S.h-F.h) := by
  cases base <;> unfold eta gap C <;> ring

theorem eta_difference (P : Tiles) (S F : Tile) :
    eta P S F W H - eta P S F H W = Δ*F.w := by
  unfold eta Δ
  ring

theorem long_formula (P : Tiles) (S F : Tile) :
    eta P S F W H = e - 3*((S.h+F.w)/2-W/3)^2 - (S.h-F.w)^2/4 -
      (width P-H)*S.h - F.w*(F.h-F.w) := by
  rw [eta_formula _ _ _ .long, e_eq]
  unfold gap
  linarith only [Wsq]

namespace Start
variable (i : Start P S T) (f : Leader S T F)
include i f

theorem eta_short : eta P S F H W ≤ e := by
  obtain ⟨g,s,t,_⟩ := i.lb f
  rw [eta_formula _ _ _ .short,e_eq]
  linarith only [Hsq,sq_nonneg (S.h-H/2),sq_nonneg (F.w-H/2),
    mul_le_mul_of_nonneg_right (g.trans_le s).le S.hn,mul_le_mul_of_nonneg_left t F.wn]

theorem eta_long (p : H ≤ width P) : eta P S F W H ≤ e := by
  rw [long_formula]
  linarith only [sq_nonneg ((S.h+F.w)/2-W/3),sq_nonneg (S.h-F.w),
    mul_nonneg (sub_nonneg.mpr p) S.hn,mul_nonneg F.wn (sub_nonneg.mpr (i.tail _ f.mem).1)]

theorem high (h : 0 < eta P S F W H) : Δ < F.w := by
  obtain ⟨g,s,t,v⟩ := i.lb f
  have hl : C - 1 < H^2/4 + F.w*(W-F.w) := by
    rw [eta_formula _ _ _ .long] at h
    linarith only [h,sq_nonneg (S.h-H/2),mul_le_mul_of_nonneg_right (g.trans_le s).le S.hn,
      mul_le_mul_of_nonneg_left t F.wn]
  have heq : C-1 = H^2/4 + Δ*H := by unfold C Δ; linarith only [Hsq]
  by_contra! bad
  have h₁ : 0 ≤ H-F.w := sub_nonneg.mpr (t.trans (v.trans i.uh.le))
  rw [heq] at hl
  have h₂ := mul_nonneg (sub_nonneg.mpr bad) h₁
  unfold Δ at h₂ hl
  linarith only [hl,h₂]

theorem margin_short :
    2 * eta P S F H W + S.h^2/8 < (H-width P)*S.h - 1/100 := by
  obtain ⟨g,s,t,_⟩ := i.lb f
  have h₁ := mul_le_mul_of_nonneg_right (g.trans_le s).le S.hn
  unfold gap at h₁
  rw [eta_formula _ _ _ .short]
  unfold gap
  have h₂ := mul_le_mul_of_nonneg_left t F.wn
  have h₃ : 3 - 13*C/7 < -(1/100 : ℝ) := by linarith only [Clo]
  linarith only [h₁,h₂,h₃,Hsq,Wsq,show C = W*H from rfl,
    sq_nonneg (F.w-(H-S.h/2)/2),sq_nonneg (S.h-(2*W+H)/7)]

theorem margin_long (p : H ≤ width P) :
    2 * eta P S F W H + S.h^2/8 < (W-width P)*S.h - 1/100 := by
  rw [eta_formula _ _ _ .long]
  unfold gap
  have h₂ := mul_le_mul_of_nonneg_left (i.tail F f.mem).1 F.wn
  have h₃ : 107/33 - 2*C < -(1/100 : ℝ) := by linarith only [Clo]
  linarith only [mul_le_mul_of_nonneg_right p S.hn,h₂,h₃,Hsq,Wsq,
    sq_nonneg (F.w-(W-S.h)/2),sq_nonneg (S.h-4*H/11)]

end Start
end Universal
