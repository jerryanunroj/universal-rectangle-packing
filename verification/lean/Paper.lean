import Universal.Euclidean
import Universal.Diagonal
import Universal.SingleRow
import Universal.Countercheck
import Universal.StacksExample

/-! # The minimum area of a universal rectangular container

We choose a rectangular container before seeing the pieces. It must
hold every finite or countably infinite family of rectangles with
positive side lengths at most one and total area at most one. Each
piece may rotate independently. Pieces may touch along their boundaries,
but their interiors must be disjoint. How small can the container be?

Universal/Statement.lean defines Fits for a single family and
UniversalBox for all such families. It imports only Mathlib.
The geometric proof of Theorem 1 is independent of Proposition 2.
For Proposition 2 see BoundFor in Universal/Asymptotics.lean and
Realizes in Universal/Output.lean. -/

noncomputable section
open Set Real Filter Asymptotics
namespace Universal.Paper
open Article

/-- Theorem 1. Quarter turns suffice in the optimal box. Even with
arbitrary rotations, only this box attains the minimum area √(8/3). -/
theorem theorem1 :
    UniversalBox {0,π/2} (sqrt 2) (2/sqrt 3) ∧
    ∀ D d : ℝ, UniversalBox univ D d →
      sqrt (8/3) ≤ D*d ∧
      (D*d = sqrt (8/3) ↔
        (D = sqrt 2 ∧ d = 2/sqrt 3) ∨ (d = sqrt 2 ∧ D = 2/sqrt 3)) :=
  theorem_one

/-- Theorem 2. Below area √3, universality is equivalent to fitting
one, two and three equal squares separately, each family of area one. -/
theorem theorem2 (D d : ℝ) (pos : 0 < d) (ord : d ≤ D) (area : D*d < sqrt 3) :
    ((Test D d 1 ∧ Test D d 2 ∧ Test D d 3) ↔ sqrt 2 ≤ D ∧ 2/sqrt 3 ≤ d) ∧
    ((sqrt 2 ≤ D ∧ 2/sqrt 3 ≤ d) ↔ UniversalBox {0,π/2} D d) ∧
    (UniversalBox {0,π/2} D d ↔ UniversalBox univ D d) :=
  theorem_two D d pos ord area

/-- Proposition 1, with no upper bound on the area. -/
theorem proposition1 {D d : ℝ} (ord : d ≤ D)
    (t : Test D d 1 ∧ Test D d 2 ∧ Test D d 3) :
    sqrt 2 ≤ D ∧ (d < 2/sqrt 3 → sqrt 3 ≤ D*d) :=
  lower_tests (tests_iff.mp t) ord

/-- Proposition 2. For every admissible unsorted finite input, one
fixed program returns a correctly labelled packing. The time bound
depends on the grid mode. Both modes use linear space. -/
theorem proposition2 :
    ∃ (p : RAM.Code Tiles (List Place)) (T L : ℕ → ℝ),
      T =O[atTop] (fun n : ℕ => n * Real.log (Real.log n)) ∧
      L =O[atTop] (fun n : ℕ => (n:ℝ)) ∧
      BoundFor p .arithmetic T L ∧ BoundFor p .floor L L :=
  Article.proposition_two

/-! ## The original finite question

Universal/Request.lean asks whether every admissible finite family
of total area exactly one fits in the √2 by 2/√3 box using only
translations and quarter turns. The lower bound in rigid_minimum
allows any map preserving distances on each individual piece. -/

theorem original : Request.Original :=
  Request.original

theorem rigid_minimum :
    IsLeast {a : ℝ | ∃ D d, Request.AllFinite D d ∧ D*d = a} (sqrt (8/3)) ∧
    ∀ D d, Request.AllFinite D d → D*d = sqrt (8/3) →
      (D = sqrt 2 ∧ d = 2/sqrt 3) ∨ (d = sqrt 2 ∧ D = 2/sqrt 3) :=
  Request.minimum

/-! ## Corollaries and boundary cases -/

/-- The minimum is the same for all rectangles, for orthogonal
packings and for squares alone. Each statement includes attainment. -/
theorem minimum_areas :
    IsLeast {a : ℝ | ∃ D d, UniversalBox univ D d ∧ D*d = a} (sqrt (8/3)) ∧
    IsLeast {a : ℝ | ∃ D d, UniversalBox {0,π/2} D d ∧ D*d = a} (sqrt (8/3)) ∧
    IsLeast {a : ℝ | ∃ D d, SquareUniversal D d ∧ a = D*d} (sqrt (8/3)) := by
  refine ⟨Article.minimum,⟨⟨W,H,theorem1.1,C_eq⟩,?_⟩,C_eq ▸ square_least⟩
  rintro a ⟨D,d,h,rfl⟩
  exact (theorem1.2 D d (Article.free h)).1

/-- Testing just finite inputs of total area one gives the same optimum. -/
theorem finite_area_one :
    IsLeast {a : ℝ | ∃ D d, D*d = a ∧
      ∀ (n : ℕ) (w h : Fin n → ℝ),
        (∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1) →
        ∑ i, w i*h i = 1 → Article.Fits univ D d w h} (sqrt (8/3)) := by
  refine ⟨⟨W,H,C_eq,?_⟩,?_⟩
  · intro n w h v a
    exact Article.free theorem1.1 (Fin n) w h v
      (hasSum_fintype _).summable (by rw [tsum_fintype,a])
  · rintro a ⟨D,d,rfl,t⟩
    exact (finite_necessary t).1

/-- The quantitative version in Section 1. -/
theorem six_percent_more {D d : ℝ} (ord : d ≤ D) (t : UniversalBox univ D d)
    (a : D*d ≤ 1.06*sqrt (8/3)) : sqrt 2 ≤ D ∧ 2/sqrt 3 ≤ d := by
  rw [← C_eq] at a
  exact necessary_tests ord (a.trans_lt six_percent) (arbitrary_box.mp t).tests

/-- The strict cutoff in Theorem 2 is necessary. -/
theorem sharp_cutoff :
    Test (sqrt 3) 1 1 ∧ Test (sqrt 3) 1 2 ∧ Test (sqrt 3) 1 3 ∧
      (sqrt 3)*1 = sqrt 3 ∧ 1 < 2/sqrt 3 :=
  let h := tests_iff.mpr cutoff.1
  ⟨h.1,h.2.1,h.2.2,cutoff.2.2,cutoff.2.1⟩

/-- Exact width for three congruent squares in the nondegenerate band. -/
theorem tilted_triple {D d s : ℝ} (pos : 0 < s) (h : s ≤ d) (k : d < 2*s) :
    Article.Fits univ D d (fun _ : Fin 3 => s) (fun _ => s) ↔
      min (3*s) ((4+2*sqrt 2)*s-2*d) ≤ D :=
  arbitrary.trans (triple_exact pos h k)

end Universal.Paper
