import Universal.Squares

/-! # The minimum area and the three tests

These statements quantify over finite and countably infinite indexed
families. Width and height are independent functions of the labels. -/

noncomputable section
open Set
namespace Universal

universe v
variable {ι : Type v} {w h : ι → ℝ} {D d : ℝ}

def Pose.transpose (p : Pose) : Pose := ⟨p.y,p.x,p.b,p.a,by rw [add_comm,p.unit]⟩

theorem Pose.transpose_body (p : Pose) (w h : ℝ) :
    p.transpose.body w h = Prod.swap ⁻¹' p.body w h := by
  ext q
  rw [mem_preimage,p.mem_body,p.transpose.mem_body]
  have hx : p.transpose.localX q = p.localX q.swap := by
    simp only [localX,transpose,Prod.fst_swap,Prod.snd_swap]; ring
  have hy : p.transpose.localY q = -p.localY q.swap := by
    simp only [localY,transpose,Prod.fst_swap,Prod.snd_swap]; ring
  rw [hx,hy,abs_neg]

theorem Rotatable.swap (g : Rotatable D d w h) : Rotatable d D w h := by
  obtain ⟨p,hi,hs⟩ := g
  refine ⟨fun i => (p i).transpose,fun i => ?_,fun i j hne => ?_⟩
  · intro z hz
    rw [Pose.transpose_body] at hz
    have a := hi i (show z.swap ∈ (p i).body _ _ from hz)
    exact ⟨a.2,a.1⟩
  · have hi' (p : Pose) (a b : ℝ) :
        interior (p.transpose.body a b) = Prod.swap ⁻¹' interior (p.body a b) := by
      rw [Pose.transpose_body]
      exact ((Homeomorph.prodComm ℝ ℝ).preimage_interior _).symm
    change Disjoint (interior ((p i).transpose.body _ _)) (interior ((p j).transpose.body _ _))
    rw [hi',hi',disjoint_left]
    exact fun _ a b => disjoint_left.mp (hs i j hne) a b

structure IsUniversal (D d : ℝ) : Prop where
  pack : ∀ {I : Type} [Countable I] {a b : I → ℝ}, Admissible a b → Rotatable D d a b

structure IsOrthogonalUniversal (D d : ℝ) : Prop where
  pack : ∀ {I : Type} [Countable I] {a b : I → ℝ}, Admissible a b → Orthogonal D d a b

theorem IsUniversal.swap (h : IsUniversal D d) : IsUniversal d D :=
  ⟨fun a => (h.pack a).swap⟩

theorem IsOrthogonalUniversal.swap (h : IsOrthogonalUniversal D d) :
    IsOrthogonalUniversal d D := ⟨fun a => (h.pack a).swap⟩

theorem IsOrthogonalUniversal.free (h : IsOrthogonalUniversal D d) : IsUniversal D d :=
  ⟨fun a => (h.pack a).rotate⟩

theorem IsUniversal.tests (h : IsUniversal D d) : ThreeTests D d :=
  ⟨h.pack (test_exact (n := 1) (by decide)).1,h.pack (test_exact (n := 2) (by decide)).1,
    h.pack (test_exact (n := 3) (by decide)).1⟩

theorem sufficient (hD : W ≤ D) (hd : H ≤ d) : IsOrthogonalUniversal D d :=
  ⟨fun a => (orthogonal_packing a).mono hD hd⟩

theorem optimal_container : IsOrthogonalUniversal W H := sufficient le_rfl le_rfl

theorem necessary_tests (hd : d ≤ D) (bound : D*d < Real.sqrt 3) (t : ThreeTests D d) :
    W ≤ D ∧ H ≤ d :=
  ⟨t.width hd,le_of_not_gt fun h => (not_le.mpr bound) (t.short h)⟩

/-- Theorem 2. The three conditions are equivalent below the cutoff. -/
theorem three_tests (hd : d ≤ D) (bound : D*d < Real.sqrt 3) :
    (ThreeTests D d ↔ W ≤ D ∧ H ≤ d) ∧
    (W ≤ D ∧ H ≤ d ↔ IsOrthogonalUniversal D d) ∧
    (IsOrthogonalUniversal D d ↔ IsUniversal D d) := by
  have f := necessary_tests hd bound
  exact ⟨⟨f,fun h => (sufficient h.1 h.2).free.tests⟩,
    ⟨fun h => sufficient h.1 h.2,fun h => f h.free.tests⟩,
    ⟨IsOrthogonalUniversal.free,fun h => (f h.tests).elim sufficient⟩⟩

theorem ordered_minimum (hd : d ≤ D) (h : ThreeTests D d) :
    C ≤ D*d ∧ (D*d = C → D = W ∧ d = H) := by
  rcases lt_or_ge (D*d) (Real.sqrt 3) with b|b
  · obtain ⟨x,y⟩ := necessary_tests hd b h
    have m := mul_le_mul x y Hpos.le (Wpos.le.trans x)
    refine ⟨m,?_⟩
    unfold C
    intro eq
    have h₁ := mul_le_mul_of_nonneg_left y (Wpos.le.trans x)
    have h₂ := mul_le_mul_of_nonneg_right x (Hpos.le.trans y)
    exact ⟨le_antisymm (le_of_mul_le_mul_right (by linarith only [h₁,eq]) Hpos) x,
      le_antisymm (le_of_mul_le_mul_left (by linarith only [h₂,eq]) Wpos) y⟩
  · have a := C_small.trans_le b
    exact ⟨a.le,fun he => (ne_of_lt a he.symm).elim⟩

theorem IsUniversal.minimum (h : IsUniversal D d) :
    C ≤ D*d ∧ (D*d = C ↔ (D = W ∧ d = H) ∨ (D = H ∧ d = W)) := by
  have rev : (D = W ∧ d = H) ∨ (D = H ∧ d = W) → D*d = C := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    exact mul_comm _ _
  rcases le_total d D with x|x
  · have g := ordered_minimum x h.tests
    exact ⟨g.1,fun e => .inl (g.2 e),rev⟩
  have g := ordered_minimum x h.swap.tests
  rw [mul_comm d D] at g
  exact ⟨g.1,fun e => .inr (g.2 e).symm,rev⟩

/-- Theorem 1. This statement exposes the radicals, gives attainment
for every input, and permits arbitrary independent rotations for necessity. -/
theorem main :
    IsOrthogonalUniversal (Real.sqrt 2) (2 / Real.sqrt 3) ∧
    ∀ X Y : ℝ, IsUniversal X Y →
      Real.sqrt (8/3) ≤ X*Y ∧
      (X*Y = Real.sqrt (8/3) ↔
        (X = Real.sqrt 2 ∧ Y = 2 / Real.sqrt 3) ∨
        (X = 2 / Real.sqrt 3 ∧ Y = Real.sqrt 2)) := by
  rw [← C_eq]
  exact ⟨optimal_container,fun _ _ h => h.minimum⟩

theorem least_area :
    IsLeast {a : ℝ | ∃ X Y : ℝ, IsUniversal X Y ∧ a = X*Y} (Real.sqrt (8/3)) := by
  rw [← C_eq]
  refine ⟨⟨W,H,optimal_container.free,rfl⟩,?_⟩
  rintro a ⟨X,Y,h,rfl⟩
  exact h.minimum.1

end Universal
