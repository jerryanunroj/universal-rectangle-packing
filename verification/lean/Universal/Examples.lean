import Universal.Sharp

/-! # Sharp cutoff and independence of the tests -/

noncomputable section
namespace Universal

variable {D d : ℝ}

theorem unit_pass (a : 1 ≤ D) (b : 1 ≤ d) : test D d 1 := by
  rw [test_one]
  exact (square_row (n := 1) zero_lt_one (by simpa) b).rotate

theorem pair_pass (a : W ≤ D) (b : W/2 ≤ d) : test D d 2 := by
  rw [test_two]
  exact (square_row (n := 2) (half_pos Wpos) (by norm_num; linarith) b).rotate

theorem triple_pass (a : Real.sqrt 3 ≤ D) (b : H/2 ≤ d) : test D d 3 := by
  rw [test_three]
  rw [root_three] at a
  exact (square_row (n := 3) (half_pos Hpos) (by norm_num; linarith) b).rotate

theorem cutoff : ThreeTests (Real.sqrt 3) 1 ∧ 1 < H ∧ Real.sqrt 3 * 1 = Real.sqrt 3 := by
  have h : W < Real.sqrt 3 := by rw [root_three]; linarith only [Hlo,Whi]
  exact ⟨⟨unit_pass (by linarith only [h,Wlo]) le_rfl,
      pair_pass h.le (by linarith only [Whi]),triple_pass le_rfl (by linarith only [Hhi])⟩,
    Hgt,mul_one _⟩

theorem need_one :
    Real.sqrt 3*(1/Real.sqrt 2) < Real.sqrt 3 ∧
    ¬ test (Real.sqrt 3) (1/Real.sqrt 2) 1 ∧
    test (Real.sqrt 3) (1/Real.sqrt 2) 2 ∧ test (Real.sqrt 3) (1/Real.sqrt 2) 3 := by
  have he : 1 / Real.sqrt 2 = W/2 := (div_eq_iff Wpos.ne').mpr (by
    change 1 = W/2*W; linarith only [Wsq])
  rw [he]
  have h : W < Real.sqrt 3 := by rw [root_three]; linarith only [Hlo,Whi]
  refine ⟨?_,?_,pair_pass h.le le_rfl,triple_pass le_rfl (by linarith only [HW])⟩
  · have h₁ : 0 < Real.sqrt 3 := by positivity
    linarith only [mul_lt_mul_of_pos_left (by linarith only [Whi] : W/2 < 1) h₁]
  · rw [test_one]
    rintro ⟨p,hp,_⟩
    linarith only [((p 0).minimum zero_lt_one (hp 0)).2,Whi]

theorem need_two :
    H*H < Real.sqrt 3 ∧ test H H 1 ∧ ¬ test H H 2 ∧ test H H 3 := by
  refine ⟨by rw [root_three]; linarith only [Hsq,Hlo],unit_pass Hgt.le Hgt.le,?_,?_⟩
  · rw [test_two]
    intro h
    have t := two_squares_width (half_pos Wpos) (by linarith only [HW] : H < 2*(W/2)) h
    linarith only [t,HW]
  · rw [test_three]
    exact (square_corner (half_pos Hpos) (by linarith) (by linarith)).rotate

theorem need_three :
    W*1 < Real.sqrt 3 ∧ test W 1 1 ∧ test W 1 2 ∧ ¬ test W 1 3 := by
  have h : W*1 < Real.sqrt 3 := by rw [root_three]; linarith only [Hlo,Whi]
  have a := unit_pass (by linarith only [Wlo] : 1 ≤ W) le_rfl
  have b := pair_pass (le_refl W) (by linarith only [Whi] : W/2 ≤ 1)
  exact ⟨h,a,b,fun c => not_le.mpr h (ThreeTests.short ⟨a,b,c⟩ Hgt)⟩

/-- The two prescribed orientations used in the introduction. -/
theorem fixed_orientations {p r : Coord} (hp : Inside D d p) (hr : Inside D d r)
    (a : p.2 = (1,1/2)) (b : r.2 = (1/2,1)) (h : Separate p r) :
    3/2 ≤ D ∨ 3/2 ≤ d := by
  simp only [Inside,Separate,a,b] at hp hr h
  by_contra! g
  rcases h with h|h|h|h <;> linarith

/-- The illustrative three-piece input, in units of 1/12. -/
def firstExample : Tiles :=
  [⟨7,10,by norm_num,by norm_num,0⟩,⟨3,8,by norm_num,by norm_num,0⟩]

def square7 : Tile := ⟨7,7,by norm_num,by norm_num,0⟩

theorem near_misses :
    area (firstExample ++ [square7]) = 143 ∧
    12*W < block firstExample (12*H-7) + 7 ∧
    12*H < block firstExample (12*W-7) + 7 ∧
    Fits (firstExample ++ [square7]) 15 10 := by
  refine ⟨by norm_num [firstExample,square7,Tile.area],?_,?_,?_⟩
  · simp only [firstExample,block_cons,block_nil]
    split_ifs <;> linarith [Whi,Hhi]
  · simp only [firstExample,block_cons,block_nil]
    split_ifs <;> linarith [Whi,Hhi]
  · let p : Tile := ⟨7,10,by norm_num,by norm_num,0⟩
    let t : Tile := ⟨3,8,by norm_num,by norm_num,0⟩
    have a : Fits [p] 7 10 := Fits.one le_rfl le_rfl
    have b : Fits [t] 8 3 := (Fits.one le_rfl le_rfl).swap
    have c : Fits [square7] 8 7 := Fits.one (by norm_num [square7]) le_rfl
    have r := b.above c (by norm_num) (by norm_num) (by norm_num : (3:ℝ)+7 ≤ 10)
    exact a.side r (by norm_num) (by norm_num) (by norm_num)

end Universal
