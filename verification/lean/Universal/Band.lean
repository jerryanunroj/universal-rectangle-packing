import Universal.Motion

/-! # The common band

For any inclination, the concentric upright core lies in the tilted
square. It crosses every height in the common band. -/

noncomputable section
open Set
namespace Universal

def sign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
theorem sign_abs (x : ℝ) : |sign x| = 1 := by unfold sign; split <;> norm_num
theorem sign_mul (x : ℝ) : x * sign x = |x| := by
  unfold sign
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (lt_of_not_ge h)]

namespace Pose
variable (p : Pose)

def mag := |p.a|+|p.b|
def radius (s : ℝ) := s*p.mag/2
def core (s : ℝ) := s-p.radius s

theorem mag_sq : p.mag^2 = 1+2 * |p.a| * |p.b| := by
  unfold mag
  rw [add_sq,sq_abs,sq_abs]
  linarith only [p.unit]

theorem mag_low : 1 ≤ p.mag := by
  have h : 0 ≤ p.mag := add_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith only [p.mag_sq,h,mul_nonneg (abs_nonneg p.a) (abs_nonneg p.b)]

theorem mag_high : p.mag ≤ W := by
  have h : p.mag^2 ≤ 2 := by
    have a : |p.a|^2 + |p.b|^2 = 1 := by rw [sq_abs,sq_abs,p.unit]
    linarith only [a,p.mag_sq,sq_nonneg (|p.a|-|p.b|)]
  nlinarith only [h,Wsq,Wpos]

theorem a_le : |p.a| ≤ 1 := by nlinarith only [p.unit,sq_nonneg p.b,sq_abs p.a]
theorem b_le : |p.b| ≤ 1 := by nlinarith only [p.unit,sq_nonneg p.a,sq_abs p.b]

variable {s D d x y r : ℝ}

theorem core_pos (hs : 0 < s) : 0 < p.core s := by
  unfold core radius
  linarith only [mul_lt_mul_of_pos_left
    (by linarith only [p.mag_high,Whi] : p.mag < 2) hs]

theorem core_fit (hs : 0 ≤ s) : p.mag * p.core s ≤ s/2 := by
  unfold core radius
  linarith only [mul_nonneg hs (sq_nonneg (p.mag-1))]

theorem coords_le (hx : |x-p.x| ≤ r) (hy : |y-p.y| ≤ r) :
    |p.localX (x,y)| ≤ p.mag*r ∧ |p.localY (x,y)| ≤ p.mag*r := by
  simp only [localX,localY,mag]
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_neg,add_comm (|p.a|),add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

theorem core_closed (hs : 0 ≤ s) (hx : |x-p.x| ≤ p.core s) (hy : |y-p.y| ≤ p.core s) :
    (x,y) ∈ p.body s s :=
  p.mem_body.mpr ⟨(p.coords_le hx hy).1.trans (p.core_fit hs),
    (p.coords_le hx hy).2.trans (p.core_fit hs)⟩

theorem core_open (hs : 0 < s) (hx : |x-p.x| < p.core s) (hy : |y-p.y| < p.core s) :
    (x,y) ∈ interior (p.body s s) := by
  have ht := p.coords_le (le_max_left |x-p.x| |y-p.y|) (le_max_right _ _)
  have h := (mul_lt_mul_of_pos_left (max_lt hx hy)
    (zero_lt_one.trans_le p.mag_low)).trans_le (p.core_fit hs.le)
  exact p.mem_interior.mpr ⟨ht.1.trans_lt h,ht.2.trans_lt h⟩

theorem signed (s : ℝ) (hs : 0 ≤ s) (c : ℝ) : |sign c*(s/2)| ≤ s/2 := by
  rw [abs_mul,sign_abs,one_mul,abs_of_nonneg (by positivity)]

theorem extrema (hs : 0 ≤ s) (fit : FitsAt p D d s s) :
    p.radius s ≤ p.x ∧ p.x + p.radius s ≤ D ∧
    p.radius s ≤ p.y ∧ p.y + p.radius s ≤ d := by
  have t (a b : ℝ) (ha : |a| ≤ s/2) (hb : |b| ≤ s/2) :
      p.toPlane a b ∈ container D d :=
    fit (p.mem_body.mpr (by simpa only [localX_plane,localY_plane] using And.intro ha hb))
  have h₁ := (t _ _ (signed s hs p.a) (by rw [abs_neg]; exact signed s hs p.b :
    |-(sign p.b*(s/2))| ≤ s/2)).1.2
  have h₂ := (t _ _ (by rw [abs_neg]; exact signed s hs p.a :
    |-(sign p.a*(s/2))| ≤ s/2) (signed s hs p.b)).1.1
  have h₃ := (t _ _ (signed s hs p.b) (signed s hs p.a)).2.2
  have h₄ := (t _ _ (by rw [abs_neg]; exact signed s hs p.b : |-(sign p.b*(s/2))| ≤ s/2)
    (by rw [abs_neg]; exact signed s hs p.a : |-(sign p.a*(s/2))| ≤ s/2)).2.1
  simp only [toPlane,mul_neg,← mul_assoc,sign_mul] at h₁ h₂ h₃ h₄
  unfold radius mag
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem minimum (hs : 0 < s) (fit : FitsAt p D d s s) : s ≤ D ∧ s ≤ d := by
  obtain ⟨l,r,b,t⟩ := p.extrema hs.le fit
  unfold radius at l r b t
  constructor <;> linarith only [l,r,b,t,mul_le_mul_of_nonneg_left p.mag_low hs.le]

theorem band_core (hs : 0 ≤ s) (fit : FitsAt p D d s s)
    (h₁ : d-s ≤ y) (h₂ : y ≤ s) (hx : |x-p.x| ≤ p.core s) : (x,y) ∈ p.body s s := by
  obtain ⟨_,_,a,b⟩ := p.extrema hs fit
  apply p.core_closed hs hx
  rw [abs_le]
  unfold core
  constructor <;> linarith only [a,b,h₁,h₂]

theorem band_open (hs : 0 < s) (fit : FitsAt p D d s s)
    (h₁ : d-s < y) (h₂ : y < s) (hx : |x-p.x| < p.core s) :
    (x,y) ∈ interior (p.body s s) := by
  obtain ⟨_,_,a,b⟩ := p.extrema hs.le fit
  apply p.core_open hs hx
  rw [abs_lt]
  unfold core
  constructor <;> linarith only [a,b,h₁,h₂]

theorem band_center (hs : 0 < s) (fit : FitsAt p D d s s)
    (h₁ : d-s < y) (h₂ : y < s) : (p.x,y) ∈ interior (p.body s s) :=
  p.band_open hs fit h₁ h₂ (by simpa using p.core_pos hs)

end Pose
end Universal
