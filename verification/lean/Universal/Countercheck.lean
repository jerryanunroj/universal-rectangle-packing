import Universal.Axis

/-! # A negative control for the gap argument

The one-list hypotheses alone do not justify using two lists together.
At target area one, both members of this pair are necessary. -/

noncomputable section
open Set Real
namespace Universal.Article

def mixedShort (i : Bool) : ℝ := if i then 15/16 else 73/128
def mixedLong (i : Bool) : ℝ := if i then 1 else 7/4

theorem mixed_obstruction :
    let b : ℝ := 3/2
    let u : ℝ := 21/8
    0 < sqrt 2 ∧ sqrt 2 ≤ b ∧ b + 1 ≤ u ∧ u ≤ 6*b ∧
    (∀ i, 0 < mixedShort i ∧ mixedShort i ≤ mixedLong i ∧ mixedShort i ≤ b ∧
      mixedLong i ≤ u ∧ mixedShort i*mixedLong i < 1) ∧
    b < mixedLong false ∧ mixedLong true ≤ b ∧
    1 < mixedShort false*mixedLong false + mixedShort true*mixedLong true ∧
    ¬ Fits {0,π/2} u b mixedShort mixedLong := by
  refine ⟨Wpos,show W ≤ 3/2 by linarith only [Whi],by norm_num,by norm_num,?_,?_,?_,?_,?_⟩
  · intro i; cases i <;> norm_num [mixedShort,mixedLong]
  · norm_num [mixedLong]
  · norm_num [mixedLong]
  · norm_num [mixedShort,mixedLong]
  rw [right_angles_iff (by intro i;cases i <;> norm_num [mixedShort,mixedLong])]
  rintro ⟨z,f,g⟩
  obtain ⟨h,a⟩ := f false
  obtain ⟨k,c⟩ := f true
  have t := g false true (by decide)
  rcases h with h|h <;> rcases k with k|k <;>
    simp only [Separate,Inside,h,k,mixedLong,mixedShort,Bool.false_eq_true,ite_false,ite_true] at a c t <;>
    rcases t with t|t|t|t <;> linarith

end Universal.Article
