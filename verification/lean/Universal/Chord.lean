import Universal.Band

/-! # A horizontal chord through the band

A horizontal segment of length l fits if its midpoint lies in the
rectangle obtained by reducing the two local half-sides by the
projections of l/2. This treats all inclinations together. -/

noncomputable section
open Set
namespace Universal

def chord (s d : ℝ) := min s (2*(1+W)*s-2*d)

variable {s d D m l : ℝ}

theorem chord_pos (hs : 0 < s) (hd : d < 2*s) : 0 < chord s d := by
  apply lt_min hs
  linarith only [hd,mul_lt_mul_of_pos_right (by linarith only [Wlo] : 1 < W) hs]

theorem concave_chord (h : 1 ≤ m) (k : m ≤ W) (hl : 0 ≤ l)
    (hd : d ≤ 2*s) (hs : l ≤ 2*(1+W)*s-2*d) :
    2*(d-s) ≤ 2*s*m - (m^2-1)*l := by
  have h₁ := mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hd)
  have h₂ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs)
  have hw : 0 < W-1 := by linarith only [Wlo]
  have h₃ := mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr h))
    (mul_nonneg (sub_nonneg.mpr k) hl)
  apply le_of_mul_le_mul_left _ hw
  linarith only [h₁,h₂,h₃,congrArg (fun t => (m-1)*l*t) Wsq]

theorem normalized_height {x r : ℝ} (hr : |x| ≤ r) :
    ∃ v : ℝ, |v| ≤ 1 ∧ r*v = x := by
  rcases eq_or_lt_of_le ((abs_nonneg _).trans hr) with he|he
  · have hx : x = 0 := abs_nonpos_iff.mp (hr.trans he.ge)
    exact ⟨0,by norm_num,by rw [mul_zero,hx]⟩
  exact ⟨x/r,by rw [abs_div,abs_of_pos he,div_le_iff₀ he,one_mul]; exact hr,
    mul_div_cancel₀ _ he.ne'⟩

namespace Pose
variable (p : Pose)

theorem midpoint {A B y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : |y-p.y| ≤ |p.b| * A + |p.a| * B) :
    ∃ x, |p.localX (x,y)| ≤ A ∧ |p.localY (x,y)| ≤ B := by
  obtain ⟨v,hv,he⟩ := normalized_height hy
  let f := sign p.b * A * v
  let g := sign p.a * B * v
  have h : (p.toPlane f g).2 = y := by
    simp only [toPlane,f,g,← mul_assoc,sign_mul]
    linarith only [he]
  refine ⟨(p.toPlane f g).1,?_⟩
  have heq : ((p.toPlane f g).1,y) = p.toPlane f g := Prod.ext rfl h.symm
  rw [heq,localX_plane,localY_plane]
  simp only [f,g,abs_mul,sign_abs,one_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left hv ha,
    by simpa using mul_le_mul_of_nonneg_left hv hb⟩

theorem extend {x y : ℝ}
    (h₁ : |p.localX (x,y)| ≤ (s - |p.a| * l)/2)
    (h₂ : |p.localY (x,y)| ≤ (s - |p.b| * l)/2) (z : ℝ) (hz : |z-x| ≤ l/2) :
    (z,y) ∈ p.body s s := by
  apply p.mem_body.mpr
  have hx : p.localX (z,y) = p.localX (x,y)+p.a*(z-x) := by simp only [localX]; ring
  have hy : p.localY (z,y) = p.localY (x,y)+(-p.b)*(z-x) := by simp only [localY]; ring
  rw [hx,hy]
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [h₁,mul_le_mul_of_nonneg_left hz (abs_nonneg p.a)]
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_neg]
    linarith only [h₂,mul_le_mul_of_nonneg_left hz (abs_nonneg p.b)]

theorem chord_from_extrema (hs : 0 < s) (hd : d < 2*s)
    (lo : p.radius s ≤ p.y) (hi : p.y + p.radius s ≤ d) :
    ∃ x y : ℝ, d-s ≤ y ∧ y ≤ s ∧
      ∀ z, |z-x| ≤ chord s d / 2 → (z,y) ∈ p.body s s := by
  let l := chord s d
  let A := (s - |p.a| * l)/2
  let B := (s - |p.b| * l)/2
  let r := |p.b| * A + |p.a| * B
  have hl := (chord_pos hs hd).le
  have lt : l ≤ s := min_le_left _ _
  have ha : 0 ≤ A := by unfold A; linarith only [lt,mul_le_mul_of_nonneg_right p.a_le hl]
  have hb : 0 ≤ B := by unfold B; linarith only [lt,mul_le_mul_of_nonneg_right p.b_le hl]
  have hr : 0 ≤ r := add_nonneg (mul_nonneg (abs_nonneg _) ha) (mul_nonneg (abs_nonneg _) hb)
  have he : d-s ≤ p.radius s + r := by
    have h := concave_chord p.mag_low p.mag_high (show 0 ≤ l from hl) hd.le
      (min_le_right s (2*(1+W)*s-2*d))
    have m := congrArg (fun t => t*l) p.mag_sq
    unfold radius mag r A B
    unfold mag at m h
    linarith only [h,m]
  let y := max (d-s) (p.y-r)
  have hy : y ≤ s := max_le (by linarith only [hd]) (by linarith only [he,hi])
  have near : |y-p.y| ≤ r := by
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
    exact ⟨le_trans (by linarith : -r+p.y ≤ p.y-r) (le_max_right _ _),
      max_le (by linarith only [he,lo]) (by linarith only [hr])⟩
  obtain ⟨x,hx,hx'⟩ := p.midpoint ha hb near
  exact ⟨x,y,le_max_left _ _,hy,p.extend hx hx'⟩

theorem common_chord (hs : 0 < s) (hd : d < 2*s) (fit : FitsAt p D d s s) :
    ∃ x y : ℝ, d-s ≤ y ∧ y ≤ s ∧
      ∀ z, |z-x| ≤ chord s d / 2 → (z,y) ∈ p.body s s := by
  obtain ⟨_,_,lo,hi⟩ := p.extrema hs.le fit
  exact p.chord_from_extrema hs hd lo hi

end Pose
end Universal
