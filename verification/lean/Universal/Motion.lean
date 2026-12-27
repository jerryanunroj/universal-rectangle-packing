import Universal.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Rectangles in the plane

The two columns of the rotation matrix are (a,b) and (-b,a). The
rectangle is the inverse image of a closed product of intervals in
local coordinates. Separation uses ordinary topological interiors. -/

noncomputable section
open Set
namespace Universal

abbrev Point := ℝ × ℝ

structure Pose where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  unit : a^2+b^2 = 1

namespace Pose

def rotate (x y θ : ℝ) : Pose := ⟨x,y,Real.cos θ,Real.sin θ,Real.cos_sq_add_sin_sq θ⟩

variable (p : Pose)

/-- The unit-vector model includes exactly all rotation angles. -/
theorem angle : ∃ θ, p = rotate p.x p.y θ := by
  have ha : -1 ≤ p.a := by nlinarith only [p.unit,sq_nonneg p.b]
  have hb : p.a ≤ 1 := by nlinarith only [p.unit,sq_nonneg p.b]
  have c := Real.cos_arccos ha hb
  have s := Real.sin_arccos p.a
  rw [show 1-p.a^2 = p.b^2 by linarith only [p.unit],Real.sqrt_sq_eq_abs] at s
  rcases le_total 0 p.b with h|h
  · refine ⟨Real.arccos p.a,?_⟩
    rw [abs_of_nonneg h] at s
    simp only [rotate,c,s]
  · refine ⟨-Real.arccos p.a,?_⟩
    rw [abs_of_nonpos h] at s
    simp only [rotate,Real.cos_neg,Real.sin_neg,c,s,neg_neg]

def localX (q : Point) := p.a*(q.1-p.x) + p.b*(q.2-p.y)
def localY (q : Point) := -p.b*(q.1-p.x) + p.a*(q.2-p.y)
def toPlane (x y : ℝ) : Point := (p.x+p.a*x-p.b*y,p.y+p.b*x+p.a*y)

@[simp] theorem localX_plane (x y : ℝ) : p.localX (p.toPlane x y) = x := by
  simp only [localX,toPlane]
  linear_combination x * p.unit
@[simp] theorem localY_plane (x y : ℝ) : p.localY (p.toPlane x y) = y := by
  simp only [localY,toPlane]
  linear_combination y * p.unit

theorem plane_local (q : Point) : p.toPlane (p.localX q) (p.localY q) = q := by
  apply Prod.ext
  · simp only [toPlane,localX,localY]
    linear_combination (q.1-p.x) * p.unit
  · simp only [toPlane,localX,localY]
    linear_combination (q.2-p.y) * p.unit

def frame : Point ≃ₜ Point where
  toFun q := (p.localX q,p.localY q)
  invFun q := p.toPlane q.1 q.2
  left_inv := p.plane_local
  right_inv := by intro q; simp
  continuous_toFun := by unfold localX localY; fun_prop
  continuous_invFun := by unfold toPlane; fun_prop

def body (w h : ℝ) : Set Point :=
  p.frame ⁻¹' (Icc (-(w/2)) (w/2) ×ˢ Icc (-(h/2)) (h/2))

theorem mem_body {w h : ℝ} {q : Point} :
    q ∈ p.body w h ↔ |p.localX q| ≤ w/2 ∧ |p.localY q| ≤ h/2 := by
  rw [abs_le,abs_le]
  rfl

theorem mem_interior {w h : ℝ} {q : Point} :
    q ∈ interior (p.body w h) ↔ |p.localX q| < w/2 ∧ |p.localY q| < h/2 := by
  rw [body,← p.frame.preimage_interior,interior_prod_eq,interior_Icc,interior_Icc,abs_lt,abs_lt]
  rfl

theorem distance_sq (q r : Point) :
    (p.localX q-p.localX r)^2 + (p.localY q-p.localY r)^2 =
      (q.1-r.1)^2 + (q.2-r.2)^2 := by
  unfold localX localY
  linear_combination ((q.1-r.1)^2 + (q.2-r.2)^2) * p.unit

end Pose

def container (D d : ℝ) : Set Point := Icc 0 D ×ˢ Icc 0 d

def FitsAt (p : Pose) (D d w h : ℝ) := p.body w h ⊆ container D d

def DisjointAt (p q : Pose) (w h u v : ℝ) :=
  Disjoint (interior (p.body w h)) (interior (q.body u v))

universe v
variable {ι : Type v} {w h : ι → ℝ} {D d : ℝ}

def Rotatable (D d : ℝ) (w h : ι → ℝ) : Prop :=
  ∃ p : ι → Pose, (∀ i, FitsAt (p i) D d (w i) (h i)) ∧
    ∀ i j, i ≠ j → DisjointAt (p i) (p j) (w i) (h i) (w j) (h j)

def axisBody (z : Coord) : Set Point :=
  Icc z.1.1 (z.1.1+z.2.1) ×ˢ Icc z.1.2 (z.1.2+z.2.2)

theorem axis_inside {z : Coord} (iz : Inside D d z) : axisBody z ⊆ container D d :=
  prod_mono (Icc_subset_Icc iz.1 iz.2.2.1) (Icc_subset_Icc iz.2.1 iz.2.2.2)

theorem axis_apart {z r : Coord} (h : Separate z r) :
    Disjoint (interior (axisBody z)) (interior (axisBody r)) := by
  simp only [axisBody,interior_prod_eq,interior_Icc]
  rw [disjoint_left]
  rintro ⟨x,y⟩ ⟨⟨a,b⟩,⟨c,e⟩⟩ ⟨⟨f,g⟩,⟨j,k⟩⟩
  rcases h with h|h|h|h <;> linarith

theorem axis_pose {z : Coord} {x y : ℝ} (h : Oriented x y z) :
    ∃ p : Pose, p.body x y = axisBody z := by
  rcases h with h|h
  · refine ⟨⟨z.1.1+x/2,z.1.2+y/2,1,0,by norm_num⟩,?_⟩
    ext u
    simp only [Pose.mem_body,abs_le,Pose.localX,Pose.localY,axisBody,mem_prod,mem_Icc,
      h,one_mul,zero_mul,neg_zero,zero_add,add_zero]
    constructor <;> rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · refine ⟨⟨z.1.1+y/2,z.1.2+x/2,0,1,by norm_num⟩,?_⟩
    ext u
    simp only [Pose.mem_body,abs_le,Pose.localX,Pose.localY,axisBody,mem_prod,mem_Icc,
      h,one_mul,zero_mul,neg_one_mul,zero_add,add_zero]
    constructor <;> rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem Orthogonal.rotate (h₁ : Orthogonal D d w h) : Rotatable D d w h := by
  obtain ⟨z,hz,hs⟩ := h₁
  choose p hp using fun i => axis_pose (hz i).1
  refine ⟨p,fun i => ?_,fun i j h => ?_⟩
  · rw [FitsAt,hp]
    exact axis_inside (hz i).2
  · rw [DisjointAt,hp,hp]
    exact axis_apart (hs i j h)

end Universal
