import Universal.Allowance

/-! # The two endpoint products in the short-base proof -/

noncomputable section
namespace Universal

def Y (u : ℝ) := W - 2*u
def pool (u : ℝ) := (u-α) * Y u
def q (P : Tiles) := H - width P

theorem pool_eq (u : ℝ) : pool u = e - 2*(u-H/2)^2 := by
  unfold pool α Y e Δ
  ring
theorem pool_id (u : ℝ) : 1 = W*u + (H-u)*Y u + pool u := by
  unfold pool α Y
  linarith only [Wsq]
theorem pool_le (u : ℝ) : pool u ≤ e := by rw [pool_eq]; linarith only [sq_nonneg (u-H/2)]
theorem q_eq (P : Tiles) : q P = gap P - Δ := by unfold q gap Δ; ring

variable {u b d : ℝ}

theorem gap_min (u : ℝ) : pool u < α*(u-Δ-δ) := by
  have t₁ : (0.447:ℝ) ≤ α := by unfold α; linarith only [Hlo,Whi]
  have t₂ : (0.004:ℝ) ≤ α-Δ-δ := by unfold α Δ δ; linarith only [Hlo,Whi,Clo]
  have t₃ : (0:ℝ) ≤ 2*Δ-α := by unfold α Δ; linarith only [Hhi,Wlo]
  have t₄ : 2*Δ-α ≤ (0.073:ℝ) := by unfold α Δ; linarith only [Hlo,Whi]
  have t₅ := mul_le_mul t₁ t₂ (by norm_num) apos.le
  have t₆ := mul_le_mul t₄ t₄ t₃ (by norm_num)
  have id : Y u = 2*(Δ-(u-α)) := by unfold Y Δ α; ring
  rw [pool,id]
  linarith only [t₅,t₆,sq_nonneg (u-α-(2*Δ-α)/4)]

theorem gap_width (hu : α*(u-Δ-b) < pool u) : δ < b ∧ u-b < 4*Δ/3 := by
  constructor
  · apply lt_of_mul_lt_mul_left _ apos.le
    linarith only [hu,gap_min u]
  · have ht : 3*Δ/2 < α := by unfold α Δ; linarith only [Whi,Hlo]
    have hg := mul_lt_mul_of_pos_right ht Dpos
    apply lt_of_mul_lt_mul_left _ apos.le
    have t := hu.trans_le (pool_le u)
    unfold e at t
    linarith only [t,hg]

theorem endpoints : 9*e ≤ α*(W/2) ∧ 9*e ≤ (2*α)*(2*(α-Δ)) := by
  rw [e_eq,α,Δ]
  constructor <;> linarith only [Clo,Chi,Wsq,Hsq,show C = W * H from rfl]

theorem am_gm {x y a c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 9*e ≤ c*a) :
    9*Δ^2*(2*x*y) ≤ (a*x+c*y)^2 := by
  have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)
  unfold e at h'
  linarith only [h',sq_nonneg (a*x-c*y)]

theorem full_gap (lo : α ≤ u) (hi : u ≤ W/2) :
    9*pool u ≤ u^2 ∧ 9*pool u ≤ 4*(u-Δ)^2 := by
  let x := u-α
  let y := W/2-u
  have hx : 0 ≤ x := sub_nonneg.mpr lo
  have hy : 0 ≤ y := sub_nonneg.mpr hi
  have hf : pool u = 2*x*y := by unfold pool Y x y; ring
  have hu : Δ*u = W/2*x + α*y := by unfold x y α Δ; ring
  have hq : 2*Δ*(u-Δ) = 2*α*x + 2*(α-Δ)*y := by unfold x y α Δ; ring
  have ha := am_gm hx hy endpoints.1
  have hb := am_gm hx hy (a := 2*α) (c := 2*(α-Δ)) (by rw [mul_comm (2*(α-Δ))]; exact endpoints.2)
  rw [← hu,← hf] at ha
  rw [← hq,← hf] at hb
  constructor <;> apply le_of_mul_le_mul_left _ (sq_pos_of_pos Dpos)
  · linarith only [ha]
  · linarith only [hb]

/-- The key new condition for using the two lists together. -/
theorem thirds (lo : α ≤ u) (hi : u ≤ W/2) (hb : 0 ≤ b)
    (h₀ : b ≤ u-Δ) (ht : d^2 ≤ pool u - α*(u-Δ-b)) :
    3*d ≤ u ∧ 3*d ≤ 2*b := by
  have t : u-Δ ≤ α := by unfold Δ α; linarith only [hi]
  have hn : 0 ≤ u-Δ-b := sub_nonneg.mpr h₀
  have cost := mul_le_mul_of_nonneg_right (show u-Δ+b ≤ 2*α by linarith only [t,h₀]) hn
  have h₁ : 9*d^2 ≤ u^2 := by linarith only [(full_gap lo hi).1,ht,mul_nonneg apos.le hn]
  have h₂ : 9*d^2 ≤ 4*b^2 := by linarith only [(full_gap lo hi).2,ht,cost,mul_nonneg apos.le hn]
  constructor
  · nlinarith only [h₁,apos.le.trans lo]
  · nlinarith only [h₂,hb]

theorem short_gap (lo : α ≤ u) (hi : u ≤ W/2) (hd : 0 < d)
    (h₀ : b ≤ u-Δ) (ht : d^2 ≤ pool u - α*(u-Δ-b)) :
    δ < b ∧ u-b < 4*Δ/3 ∧ Gap b u d ∧ 3*d ≤ u ∧ 3*d ≤ 2*b := by
  have gg := gap_width (by linarith only [ht,sq_pos_of_pos hd] : α*(u-Δ-b) < pool u)
  have bp := dpos.trans gg.1
  have h₃ := thirds lo hi bp.le h₀ ht
  refine ⟨gg.1, gg.2, ⟨hd,bp,?_,?_⟩,h₃⟩
  · nlinarith only [h₃.2,hd,bp]
  · have le : d ≤ δ := by
      have t := mul_nonneg apos.le (sub_nonneg.mpr h₀)
      nlinarith only [ht,t,pool_le u,dsq,dpos,hd]
    linarith only [le,d_lt,h₀]

variable {P T : Tiles} {S F : Tile}

theorem short_formula (P : Tiles) (S F : Tile) :
    eta P S F H W - (S.h-F.h)*S.w =
      pool S.h - (S.h-F.w)*(H-S.h) - (F.w-S.w)*F.h - (S.w-gap P)*S.h := by
  unfold eta gap
  have ht := pool_id S.h
  unfold Y at ht
  linarith only [ht]

theorem short_allowance (i : Start P S T) (f : Leader S T F)
    (ht : 0 < eta P S F H W - (S.h-F.h)*S.w) :
    α < S.h ∧ α < F.w ∧ eta P S F H W - (S.h-F.h)*S.w ≤
      pool S.h - α*(S.h-Δ-q P) := by
  rw [short_formula] at ht ⊢
  obtain ⟨gs,sf,fh,fu⟩ := i.lb f
  have us := fh.trans fu
  have h₁ := mul_nonneg (sub_nonneg.mpr us) (sub_nonneg.mpr i.uh.le)
  have h₂ := mul_nonneg (sub_nonneg.mpr sf) F.hn
  have h₃ := mul_nonneg (sub_nonneg.mpr gs.le) S.hn
  have hu : 0 < pool S.h := by linarith only [ht,h₁,h₂,h₃]
  have y : 0 < Y S.h := by unfold Y; linarith only [i.half]
  have hα := sub_pos.mp (pos_of_mul_pos_left hu y.le)
  have hb : Y S.h ≤ H-S.h := by unfold Y; unfold α at hα; linarith only [hα,Whi,Hlo]
  have ha : α < F.w := by
    by_contra! bad
    have hh := mul_le_mul (sub_le_sub_left bad S.h) hb y.le (sub_nonneg.mpr us)
    unfold pool at ht
    linarith only [hh,ht,h₂,h₃]
  refine ⟨hα,ha,?_⟩
  have h₄ : α ≤ H - S.h := by unfold α; linarith only [i.half]
  rw [q_eq]
  linarith only [mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr us),
    mul_le_mul_of_nonneg_left (ha.le.trans fh) (sub_nonneg.mpr sf),
    mul_le_mul_of_nonneg_left hα.le (sub_nonneg.mpr gs.le)]

end Universal
