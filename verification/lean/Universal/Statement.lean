import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Statements in the language of the article

This file imports only Mathlib. Widths and heights are arbitrary
functions of the labels. The closed pieces are rotated through actual
angles in radians, then translated. Only their interiors must be
disjoint. See Article for the proofs. -/

noncomputable section
open Set Real
namespace Universal.Article

def rectangle (w h : ℝ) :=
  Icc (-(w/2)) (w/2) ×ˢ Icc (-(h/2)) (h/2)

def placed (w h x y θ : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ =>
    (x + cos θ * p.1 - sin θ * p.2, y + sin θ * p.1 + cos θ * p.2)) '' rectangle w h

/-- The functions x, y and θ are chosen independently for each piece.
Angles may be restricted by specifying a set A. -/
def Fits {I : Type} (A : Set ℝ) (D d : ℝ) (w h : I → ℝ) :=
  ∃ x y θ : I → ℝ, (∀ i, θ i ∈ A) ∧
    (∀ i, placed (w i) (h i) (x i) (y i) (θ i) ⊆ Icc 0 D ×ˢ Icc 0 d) ∧
    Pairwise (fun i j =>
      Disjoint (interior (placed (w i) (h i) (x i) (y i) (θ i)))
               (interior (placed (w j) (h j) (x j) (y j) (θ j))))

def UniversalBox (A : Set ℝ) (D d : ℝ) :=
  ∀ (I : Type) [Countable I] (w h : I → ℝ),
    (∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1) →
    Summable (fun i => w i*h i) → (∑' i, w i*h i) ≤ 1 → Fits A D d w h

def Test (D d : ℝ) (n : ℕ) :=
  Fits univ D d (fun _ : Fin n => 1 / sqrt n) (fun _ : Fin n => 1 / sqrt n)

def TheoremOne : Prop :=
  UniversalBox {0,π/2} (sqrt 2) (2 / sqrt 3) ∧
  ∀ D d : ℝ, UniversalBox univ D d →
    sqrt (8/3) ≤ D*d ∧
    (D*d = sqrt (8/3) ↔
      (D = sqrt 2 ∧ d = 2 / sqrt 3) ∨ (d = sqrt 2 ∧ D = 2 / sqrt 3))

def TheoremTwo : Prop :=
  ∀ D d : ℝ, 0 < d → d ≤ D → D*d < sqrt 3 →
    ((Test D d 1 ∧ Test D d 2 ∧ Test D d 3) ↔ sqrt 2 ≤ D ∧ 2 / sqrt 3 ≤ d) ∧
    ((sqrt 2 ≤ D ∧ 2 / sqrt 3 ≤ d) ↔ UniversalBox {0,π/2} D d) ∧
    (UniversalBox {0,π/2} D d ↔ UniversalBox univ D d)

end Universal.Article
