import Universal.Walls

/-! # The three square tests with unrestricted rotations -/

noncomputable section
open Set
namespace Universal

def square (n : ℕ) (s : ℝ) : Fin n → ℝ := fun _ => s

def Squares (D d : ℝ) (n : ℕ) (s : ℝ) :=
  Rotatable D d (square n s) (square n s)

def test (D d : ℝ) (n : ℕ) := Squares D d n (1 / Real.sqrt n)
def ThreeTests (D d : ℝ) := test D d 1 ∧ test D d 2 ∧ test D d 3

theorem test_one (D d : ℝ) : test D d 1 ↔ Squares D d 1 1 := by simp [test]
theorem test_two (D d : ℝ) : test D d 2 ↔ Squares D d 2 (W/2) := by
  have h : 1 / W = W/2 := (div_eq_iff Wpos.ne').mpr (by linarith only [Wsq])
  simp only [test,Nat.cast_ofNat,show Real.sqrt 2 = W from rfl,h]
theorem test_three (D d : ℝ) : test D d 3 ↔ Squares D d 3 (H/2) := by
  have h : 1 / Real.sqrt 3 = H/2 := by unfold H; ring
  simp only [test,Nat.cast_ofNat,h]

theorem test_exact {n : ℕ} (hn : 0 < n) :
    Admissible (square n (1 / Real.sqrt n)) (square n (1 / Real.sqrt n)) ∧
      HasSum (fun _ : Fin n => 1 / Real.sqrt n * (1 / Real.sqrt n)) 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < Real.sqrt n := by positivity
  have hs : 1/Real.sqrt n ≤ 1 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [h,hp,Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsum : HasSum (fun _ : Fin n => 1 / Real.sqrt n * (1 / Real.sqrt n)) 1 := by
    have f : ∑ _ : Fin n, 1 / Real.sqrt n * (1 / Real.sqrt n) = 1 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_mul_div_comm,
        ← sq (Real.sqrt n),Real.sq_sqrt (Nat.cast_nonneg n),one_mul]
      field_simp
    have t := hasSum_fintype (fun _ : Fin n => 1 / Real.sqrt n * (1 / Real.sqrt n))
    rw [f] at t
    exact t
  exact ⟨⟨fun _ => ⟨by unfold square; positivity,hs,by unfold square; positivity,hs⟩,
    1,le_rfl,hsum⟩,hsum⟩

variable {D d s : ℝ}

theorem two_squares_width (hs : 0 < s) (hd : d < 2*s) (h : Squares D d 2 s) :
    2*s ≤ D := by
  obtain ⟨p,hp,hq⟩ := h
  exact pair_width hs hd (hp 0) (hp 1) (hq _ _ (by decide))

theorem triple_width (hs : 0 < s) (hd : d < 2*s) (h : Squares D d 3 s) :
    min (3*s) ((4+2*W)*s-2*d) ≤ D := by
  obtain ⟨p,hp,hq⟩ := h
  have ne (i j : Fin 3) (h : i ≠ j) : (p i).x ≠ (p j).x :=
    centers_ne hs hd (hp i) (hp j) (hq i j h)
  have done (i j k : Fin 3) (h₁ : (p i).x < (p j).x) (h₂ : (p j).x < (p k).x) :=
    ordered_three hs hd (hp i) (hp j) (hp k)
      (hq i j (fun eq => (ne_of_lt h₁) (by rw [eq])))
      (hq j k (fun eq => (ne_of_lt h₂) (by rw [eq]))) h₁ h₂
  rcases lt_or_gt_of_ne (ne 0 1 (by decide)) with a|a
  · rcases lt_or_gt_of_ne (ne 1 2 (by decide)) with b|b
    · exact done 0 1 2 a b
    rcases lt_or_gt_of_ne (ne 0 2 (by decide)) with c|c
    · exact done 0 2 1 c b
    exact done 2 0 1 c a
  rcases lt_or_gt_of_ne (ne 0 2 (by decide)) with b|b
  · exact done 1 0 2 a b
  rcases lt_or_gt_of_ne (ne 1 2 (by decide)) with c|c
  · exact done 1 2 0 c b
  exact done 2 1 0 c a

theorem root_three : Real.sqrt 3 = 3*H/2 :=
  (Real.sqrt_eq_iff_mul_self_eq_of_pos (by have := Hpos; positivity)).mpr
    (by linarith only [Hsq])

theorem C_small : C < Real.sqrt 3 := by rw [root_three]; linarith only [Chi,Hlo]

theorem six_percent : (1.06:ℝ)*C < Real.sqrt 3 := by
  rw [root_three]
  linarith only [Chi,Hlo]

theorem ThreeTests.unit (h : ThreeTests D d) : 1 ≤ d := by
  obtain ⟨p,hp,_⟩ := (test_one D d).mp h.1
  exact ((p 0).minimum zero_lt_one (hp 0)).2

theorem ThreeTests.width (h : ThreeTests D d) (hd : d ≤ D) : W ≤ D := by
  rcases le_or_gt W d with h'|h'
  · exact h'.trans hd
  have t := two_squares_width (half_pos Wpos) (by linarith only [h'])
    ((test_two D d).mp h.2.1)
  linarith only [t]

theorem concave_area (hd : 1 ≤ d) (hh : d ≤ H) :
    Real.sqrt 3 < ((4+2*W)*(H/2)-2*d)*d := by
  rw [root_three]
  have h₁ := mul_nonneg (sub_nonneg.mpr hh) (by linarith only [Chi,hd] : 0 ≤ 2*d-C)
  have h₂ := mul_lt_mul_of_pos_right (by linarith only [Clo] : 3/2 < C) Hpos
  unfold C at h₁ h₂
  linarith only [h₁,h₂]

theorem ThreeTests.short (h : ThreeTests D d) (hd : d < H) :
    Real.sqrt 3 ≤ D*d := by
  have ht := triple_width (half_pos Hpos) (by linarith only [hd]) ((test_three D d).mp h.2.2)
  have hp := zero_lt_one.trans_le h.unit
  rcases min_le_iff.mp ht with a|a
  · rw [root_three]
    linarith only [mul_le_mul_of_nonneg_right a hp.le,mul_le_mul_of_nonneg_left h.unit Hpos.le]
  exact (concave_area h.unit hd.le).le.trans (mul_le_mul_of_nonneg_right a hp.le)

theorem lower_tests (h : ThreeTests D d) (hd : d ≤ D) :
    W ≤ D ∧ (d < H → Real.sqrt 3 ≤ D*d) := ⟨h.width hd,h.short⟩

end Universal
