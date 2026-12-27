import Universal.Chord

/-! # The common band in an infinite strip

Here the projection is the actual image under the first coordinate.
The statement does not assume either vertical wall. -/

noncomputable section
open Set
namespace Universal.Pose
variable (p : Pose) {s a b d : ℝ}

theorem projection (hs : 0 ≤ s) :
    Prod.fst '' p.body s s = Icc (p.x-p.radius s) (p.x+p.radius s) := by
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨ha,hb⟩ := p.mem_body.mp hq
    have eq : q.1-p.x = p.a*p.localX q - p.b*p.localY q := by
      have ht := congrArg Prod.fst (p.plane_local q)
      simp only [toPlane] at ht
      linarith only [ht]
    have bound : |q.1-p.x| ≤ p.radius s := by
      rw [eq]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul]
      unfold radius mag
      linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg p.a),
        mul_le_mul_of_nonneg_left hb (abs_nonneg p.b)]
    rw [abs_le] at bound
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨v,hv,h⟩ := normalized_height (show |x-p.x| ≤ p.radius s from
      abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩)
    let u := sign p.a*(s/2)*v
    let w := -(sign p.b*(s/2)*v)
    refine ⟨p.toPlane u w,p.mem_body.mpr ?_,?_⟩
    · simp only [localX_plane,localY_plane,u,w,abs_neg,abs_mul,sign_abs,one_mul,
        abs_of_nonneg (div_nonneg hs (by norm_num : (0:ℝ) ≤ 2))]
      have t := mul_le_mul_of_nonneg_left hv (by linarith : (0:ℝ) ≤ s/2)
      simpa using t
    · simp only [toPlane,u,w,mul_neg,←mul_assoc,sign_mul]
      unfold radius mag at h
      linarith only [h]

theorem common_band (hs : 0 < s) (hd : d < 2*s)
    (strip : ∀ q ∈ p.body s s, q.2 ∈ Icc 0 d)
    (proj : Prod.fst '' p.body s s = Icc a b) :
    (∀ y ∈ Icc (d-s) s, ∀ x ∈ Icc (b-s) (a+s), (x,y) ∈ p.body s s) ∧
    (∃ y ∈ Icc (d-s) s, ∃ l r : ℝ, min s (2*(1+W)*s-2*d) ≤ r-l ∧
      ∀ x ∈ Icc l r, (x,y) ∈ p.body s s) := by
  have f (x y : ℝ) (hx : |x| ≤ s/2) (hy : |y| ≤ s/2) :
      (p.toPlane x y).2 ∈ Icc 0 d :=
    strip _ (p.mem_body.mpr (by simpa using And.intro hx hy))
  have lo := (f _ _ (by rw [abs_neg]; exact signed s hs.le p.b : |-(sign p.b*(s/2))| ≤ s/2)
      (by rw [abs_neg]; exact signed s hs.le p.a : |-(sign p.a*(s/2))| ≤ s/2)).1
  have hi := (f _ _ (signed s hs.le p.b) (signed s hs.le p.a)).2
  simp only [toPlane,mul_neg,←mul_assoc,sign_mul] at lo hi
  have low : p.radius s ≤ p.y := by unfold radius mag; linarith only [lo]
  have high : p.y+p.radius s ≤ d := by unfold radius mag; linarith only [hi]
  constructor
  · intro y hy x hx
    rw [p.projection hs.le] at proj
    have rad : 0 ≤ p.radius s := div_nonneg (mul_nonneg hs.le
      (le_trans zero_le_one p.mag_low)) (by norm_num)
    have ok : p.x-p.radius s ≤ p.x+p.radius s := by linarith only [rad]
    have ll := (show p.x-p.radius s ∈ Icc a b by rw [← proj];exact left_mem_Icc.mpr ok).1
    have rr := (show p.x+p.radius s ∈ Icc a b by rw [← proj];exact right_mem_Icc.mpr ok).2
    apply p.core_closed hs.le <;> rw [abs_le] <;> unfold core <;>
      constructor <;> linarith only [ll,rr,hx.1,hx.2,low,high,hy.1,hy.2]
  · obtain ⟨x,y,h₁,h₂,h⟩ := p.chord_from_extrema hs hd low high
    refine ⟨y,⟨h₁,h₂⟩,x-chord s d/2,x+chord s d/2,?_,?_⟩
    · unfold chord; linarith
    · intro z hz
      exact h z (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)

end Universal.Pose
