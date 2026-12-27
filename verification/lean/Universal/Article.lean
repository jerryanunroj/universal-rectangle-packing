import Universal.Statement
import Universal.Variants
import Universal.Examples

/-! # The two theorems with the independent plane-set definitions -/

noncomputable section
open Set Real
namespace Universal.Article
variable {I : Type} {w h : I → ℝ} {D d : ℝ}

theorem placed_eq (w h x y θ : ℝ) :
    placed w h x y θ = (Pose.rotate x y θ).body w h := by
  let p := Pose.rotate x y θ
  change (fun q : ℝ × ℝ => p.toPlane q.1 q.2) '' rectangle w h = p.body w h
  ext q
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    rw [p.mem_body,abs_le,abs_le]
    simp only [Pose.localX_plane,Pose.localY_plane]
    exact h
  · intro h
    exact ⟨(p.localX q,p.localY q),h,p.plane_local q⟩

theorem arbitrary : Fits univ D d w h ↔ Rotatable D d w h := by
  constructor
  · rintro ⟨x,y,θ,_,h₁,h₂⟩
    refine ⟨fun i => Pose.rotate (x i) (y i) (θ i),fun i => ?_,fun i j e => ?_⟩
    · rw [FitsAt,← placed_eq];exact h₁ i
    · rw [DisjointAt,← placed_eq,← placed_eq];exact h₂ e
  · rintro ⟨p,h₁,h₂⟩
    choose θ hθ using fun i => (p i).angle
    refine ⟨fun i => (p i).x,fun i => (p i).y,θ,fun i => mem_univ _,fun i => ?_,?_⟩
    · rw [placed_eq,← hθ];exact h₁ i
    · intro i j e
      rw [placed_eq,placed_eq,← hθ,← hθ]
      exact h₂ i j e

theorem axis {a b : ℝ} {z : Coord} (e : Oriented a b z) :
    ∃ x y θ, θ ∈ ({0,π/2} : Set ℝ) ∧ placed a b x y θ = axisBody z := by
  refine ⟨z.1.1+z.2.1/2,z.1.2+z.2.2/2,?_⟩
  rcases e with f|f
  · refine ⟨0,by simp,?_⟩
    ext p
    rw [placed_eq,Pose.mem_body,abs_le,abs_le]
    simp only [Pose.rotate,Pose.localX,Pose.localY,axisBody,f,mem_prod,mem_Icc,
      cos_zero,sin_zero,one_mul,zero_mul,neg_zero,zero_add,add_zero]
    constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · refine ⟨π/2,by simp,?_⟩
    ext p
    rw [placed_eq,Pose.mem_body,abs_le,abs_le]
    simp only [Pose.rotate,Pose.localX,Pose.localY,axisBody,f,mem_prod,mem_Icc,
      cos_pi_div_two,sin_pi_div_two,one_mul,zero_mul,neg_one_mul,zero_add,add_zero]
    constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem right_angles (c : Orthogonal D d w h) : Fits {0,π/2} D d w h := by
  obtain ⟨z,f,e⟩ := c
  choose x y θ g r using fun i => axis (f i).1
  refine ⟨x,y,θ,g,fun i => ?_,?_⟩
  · rw [r]
    exact axis_inside (f i).2
  · intro i j h
    rw [r,r]
    exact axis_apart (e i j h)

theorem arbitrary_box : UniversalBox univ D d ↔ IsUniversal D d := by
  constructor
  · intro g
    constructor
    intro ι _ w h a
    obtain ⟨t,u,h₁⟩ := a.total
    exact arbitrary.mp (g ι w h a.sides h₁.summable (h₁.tsum_eq.trans_le u))
  · intro g ι _ w h v s a
    exact arbitrary.mpr (g.pack ⟨v,_,a,s.hasSum⟩)

theorem right_angle_box (g : IsOrthogonalUniversal D d) : UniversalBox {0,π/2} D d :=
  fun _ _ _ _ v s a => right_angles (g.pack ⟨v,_,a,s.hasSum⟩)

theorem free {A : Set ℝ} (g : UniversalBox A D d) : UniversalBox univ D d := by
  intro ι c w h v s a
  obtain ⟨x,y,θ,_,u,t⟩ := g ι w h v s a
  exact ⟨x,y,θ,fun _ => mem_univ _,u,t⟩

theorem tests_iff : (Test D d 1 ∧ Test D d 2 ∧ Test D d 3) ↔ ThreeTests D d := by
  unfold Test
  simp only [arbitrary]
  rfl

theorem theorem_one : TheoremOne := by
  refine ⟨right_angle_box main.1,fun D d g => ?_⟩
  have b := main.2 D d (arbitrary_box.mp g)
  exact ⟨b.1,b.2.trans (or_congr Iff.rfl and_comm)⟩

theorem theorem_two : TheoremTwo := by
  intro D d _ a b
  obtain ⟨t,u,v⟩ := three_tests a b
  have q := u.trans v
  exact ⟨tests_iff.trans t,
    ⟨fun e => right_angle_box (u.mp e),fun e => q.mpr (arbitrary_box.mp (free e))⟩,
    ⟨free,fun e => right_angle_box (v.mpr (arbitrary_box.mp e))⟩⟩

theorem minimum :
    IsLeast {a : ℝ | ∃ D d, UniversalBox univ D d ∧ D*d = a} (sqrt (8/3)) := by
  refine ⟨⟨W,H,free theorem_one.1,C_eq⟩,?_⟩
  rintro a ⟨D,d,h,rfl⟩
  exact (theorem_one.2 D d h).1

theorem finite (n : ℕ) (w h : Fin n → ℝ)
    (sizes : ∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1)
    (area : ∑ i, w i*h i ≤ 1) : Fits {0,π/2} (sqrt 2) (2/sqrt 3) w h :=
  theorem_one.1 (Fin n) w h sizes (hasSum_fintype _).summable (by rwa [tsum_fintype])

/-- Even universality only for finite inputs of total area exactly
one already forces the lower bound and the equality cases. -/
theorem finite_necessary
    (g : ∀ (n : ℕ) (w h : Fin n → ℝ),
      (∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1) →
      ∑ i, w i*h i = 1 → Fits univ D d w h) :
    sqrt (8/3) ≤ D*d ∧
      (D*d = sqrt (8/3) → (D = sqrt 2 ∧ d = 2/sqrt 3) ∨ (d = sqrt 2 ∧ D = 2/sqrt 3)) := by
  have t (n : ℕ) (hn : 0 < n) : test D d n := by
    obtain ⟨a,h⟩ := test_exact hn
    apply arbitrary.mp
    exact g n _ _ a.sides ((hasSum_fintype _).unique h)
  have z : ThreeTests D d := ⟨t 1 (by decide),t 2 (by decide),t 3 (by decide)⟩
  rw [← C_eq]
  rcases le_total d D with a|a
  · have b := ordered_minimum a z
    exact ⟨b.1,fun e => .inl (b.2 e)⟩
  have b := ordered_minimum a
    (show ThreeTests d D from ⟨Rotatable.swap z.1,Rotatable.swap z.2.1,Rotatable.swap z.2.2⟩)
  rw [mul_comm d D] at b
  exact ⟨b.1,fun e => .inr (b.2 e)⟩

end Universal.Article
