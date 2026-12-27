import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The finite question, using only sets and real arithmetic

The rectangles start at the origin. Each gets its own translation
and its own choice between zero and a positive quarter turn.

For the lower bound we even allow each piece to be mapped by an
arbitrary function preserving squared Euclidean distances *on that
piece*. Its behavior off the piece is irrelevant. This formulation
does not prescribe a matrix, an angle, a center or an orientation.
-/

noncomputable section
open Set Real
namespace Universal.Request

def Original : Prop :=
  ∀ (n : ℕ) (w h : Fin n → ℝ),
    (∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1) →
    ∑ i, w i*h i = 1 →
    ∃ x y θ : Fin n → ℝ,
      (∀ i, θ i = 0 ∨ θ i = π/2) ∧
      let piece := fun i =>
        (fun p : ℝ × ℝ =>
          (x i + cos (θ i)*p.1 - sin (θ i)*p.2, y i + sin (θ i)*p.1 + cos (θ i)*p.2)) ''
          (Icc 0 (w i) ×ˢ Icc 0 (h i))
      (∀ i, piece i ⊆ Icc 0 (sqrt 2) ×ˢ Icc 0 (2/sqrt 3)) ∧
      ∀ i j, i ≠ j → Disjoint (interior (piece i)) (interior (piece j))

def RigidPacking {I : Type} (D d : ℝ) (w h : I → ℝ) :=
  let R := fun i => Icc 0 (w i) ×ˢ Icc 0 (h i)
  ∃ f : I → ℝ × ℝ → ℝ × ℝ,
    (∀ i, ∀ p ∈ R i, ∀ q ∈ R i,
      ((f i p).1-(f i q).1)^2 + ((f i p).2-(f i q).2)^2 =
        (p.1-q.1)^2 + (p.2-q.2)^2) ∧
    (∀ i, f i '' R i ⊆ Icc 0 D ×ˢ Icc 0 d) ∧
    ∀ i j, i ≠ j →
      Disjoint (interior (f i '' R i)) (interior (f j '' R j))

def AllFinite (D d : ℝ) : Prop :=
  ∀ (n : ℕ) (w h : Fin n → ℝ),
    (∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1) →
    ∑ i, w i*h i = 1 → RigidPacking D d w h

end Universal.Request
