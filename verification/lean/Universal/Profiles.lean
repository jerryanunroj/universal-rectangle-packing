import Universal.Shelves
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Integrating profiles in the two-stack argument

The measure is ordinary length on the real line. We use open intervals
for estimates and intervals closed on the left to record a fresh shelf. -/

noncomputable section
open MeasureTheory Set
namespace Universal

structure Charge (f : ℝ → ℝ) (v : ℝ) : Prop where
  int : Integrable f
  eq : ∫ x, f x = v

namespace Charge
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem zero : Charge (fun _ => 0) 0 :=
  ⟨integrable_zero _ _ _,integral_zero _ _⟩

theorem add (h : Charge f a) (i : Charge g b) : Charge (fun y => f y + g y) (a+b) :=
  ⟨h.int.add i.int, by rw [integral_add h.int i.int,h.eq,i.eq]⟩

theorem mono (h : Charge f a) (i : Charge g b) (le : ∀ y, f y ≤ g y) : a ≤ b := by
  rw [← h.eq,← i.eq]
  exact integral_mono h.int i.int le

theorem congr (h : Charge f a) (hg : ∀ y, f y = g y) (hb : a = b) : Charge g b :=
  funext hg ▸ hb ▸ h

theorem constant (s : Set ℝ) (hs : MeasurableSet s) (fin : volume s < ⊤) (c : ℝ) :
    Charge (s.indicator fun _ => c) (c * volume.real s) := by
  refine ⟨(integrable_indicator_iff hs).mpr (integrableOn_const fin.ne),?_⟩
  rw [integral_indicator_const _ hs,smul_eq_mul,mul_comm]

end Charge

def band (a b c : ℝ) (y : ℝ) : ℝ := if a < y ∧ y < b then c else 0
def step (a b c : ℝ) (y : ℝ) : ℝ := if a ≤ y ∧ y < b then c else 0

theorem charge_band (a b c : ℝ) : Charge (band a b c) (c * max (b-a) 0) := by
  rw [← Real.volume_real_Ioo]
  apply (Charge.constant _ measurableSet_Ioo measure_Ioo_lt_top c).congr _ rfl
  intro y
  by_cases h : y ∈ Ioo a b
  · rw [indicator_of_mem h, band,ite_eq_left (show a < y ∧ y < b from h)]
  rw [indicator_of_notMem h, band,ite_eq_right (show ¬ (a < y ∧ y < b) from h)]

theorem charge_step (a b c : ℝ) : Charge (step a b c) (c * max (b-a) 0) := by
  rw [← Real.volume_real_Ico]
  apply (Charge.constant _ measurableSet_Ico measure_Ico_lt_top c).congr _ rfl
  intro y
  by_cases h : y ∈ Ico a b
  · rw [indicator_of_mem h, step,ite_eq_left (show a ≤ y ∧ y < b from h)]
  rw [indicator_of_notMem h, step,ite_eq_right (show ¬ (a ≤ y ∧ y < b) from h)]

theorem band_cost {a b : ℝ} (h : a ≤ b) (c : ℝ) : Charge (band a b c) (c*(b-a)) := by
  simpa only [max_eq_left (sub_nonneg.mpr h)] using charge_band a b c

def aligned (l : Tiles) (a y : ℝ) : ℝ := if a ≤ y then block l (y-a) else 0

theorem aligned_nn (l : Tiles) (a y : ℝ) : 0 ≤ aligned l a y := by
  unfold aligned
  split
  · exact block_nn _ _
  exact le_rfl

theorem aligned_cost (l : Tiles) (a : ℝ) : Charge (aligned l a) (area l) := by
  induction l with
  | nil => exact Charge.zero.congr (fun y => by simp [aligned]) rfl
  | cons p l ih =>
    apply ((charge_step a (a+p.h) p.w).add ih).congr
    · intro y
      unfold aligned step
      rw [block_cons]
      by_cases h : a ≤ y
      · simp only [h, true_and,ite_true]
        simp only [show y < a+p.h ↔ y-a < p.h by constructor <;> intro hh <;> linarith]
      · simp [h]
    · simp only [add_sub_cancel_left,max_eq_left p.hn,area_cons,Tile.area]

def rowAt (P : Tiles) (Z u y : ℝ) :=
  if 0 < y ∧ y < Z-u then block P (Z-y) else 0

theorem rowAt_nn (P : Tiles) (Z u y : ℝ) : 0 ≤ rowAt P Z u y := by
  unfold rowAt
  split
  · exact block_nn _ _
  exact le_rfl

theorem rowAt_cost (P : Tiles) {u Z : ℝ} (h : u ≤ Z) :
    Charge (rowAt P Z u) (excess P u - excess P Z) := by
  induction P with
  | nil => exact Charge.zero.congr (fun y => by simp [rowAt]) (by simp)
  | cons p l ih =>
    apply ((charge_band (max 0 (Z-p.h)) (Z-u) p.w).add ih).congr
    · intro y
      unfold rowAt band
      rw [block_cons]
      have eq : max 0 (Z-p.h) < y ∧ y < Z-u ↔ (0 < y ∧ y < Z-u) ∧ Z-y < p.h := by
        rw [max_lt_iff]; constructor
        · rintro ⟨⟨h₀,h₁⟩,h₂⟩; exact ⟨⟨h₀,h₂⟩,by linarith⟩
        · rintro ⟨⟨h₀,h₂⟩,h₁⟩; exact ⟨⟨h₀,by linarith⟩,h₂⟩
      simp only [eq]
      by_cases hy : 0 < y ∧ y < Z-u <;>
        simp only [hy,true_and,false_and,ite_true,ite_false,zero_add]
    · rw [excess_cons,excess_cons]
      rcases le_total p.h Z with h₁|h₁
      · rw [max_eq_right (sub_nonneg.mpr h₁),max_eq_right (sub_nonpos.mpr h₁),
          show Z-u-(Z-p.h) = p.h-u by ring]; ring
      · rw [max_eq_left (sub_nonpos.mpr h₁),sub_zero,max_eq_left (sub_nonneg.mpr h),
          max_eq_left (sub_nonneg.mpr h₁),max_eq_left (sub_nonneg.mpr (h.trans h₁))]
        ring

theorem block_meas (P : Tiles) : Measurable (block P) := by
  induction P with
  | nil => exact measurable_const
  | cons p l ih =>
    have h : MeasurableSet {y : ℝ | y < p.h} := measurableSet_Iio
    exact (Measurable.ite h measurable_const measurable_const).add ih

theorem over_meas (N : Tiles) : Measurable (over N) := by
  simpa only [show block (flat N) = over N by funext y; exact block_flat] using block_meas (flat N)

def marks (P N : Tiles) (Z : ℝ) : Set ℝ :=
  {y | 0 < y ∧ y < Z ∧ 0 < over N y ∧ H ≤ block P (Z-y) + over N y}

def span (P N : Tiles) (Z : ℝ) := volume.real (marks P N Z)

theorem span_nn (P N : Tiles) (Z : ℝ) : 0 ≤ span P N Z := measureReal_nonneg

theorem marks_meas (P N : Tiles) (Z : ℝ) : MeasurableSet (marks P N Z) := by
  have g : Measurable (fun y => block P (Z-y)) :=
    (block_meas P).comp (measurable_const.sub measurable_id)
  have h₁ : MeasurableSet {y : ℝ | 0 < over N y} :=
    measurableSet_lt measurable_const (over_meas N)
  have h₂ : MeasurableSet {y : ℝ | H ≤ block P (Z-y) + over N y} :=
    measurableSet_le (f := fun _ => H) measurable_const (g.add (over_meas N))
  exact (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi).inter
    ((show MeasurableSet (Iio Z) from measurableSet_Iio).inter (h₁.inter h₂))

theorem marks_fin (P N : Tiles) (Z : ℝ) : volume (marks P N Z) < ⊤ :=
  lt_of_le_of_lt (measure_mono (show marks P N Z ⊆ Ioo 0 Z from fun _ h => ⟨h.1,h.2.1⟩))
    measure_Ioo_lt_top

theorem marks_bound {P N : Tiles} {Z a b : ℝ} (h : ∀ y, a < y → y < b → y ∈ marks P N Z) :
    b-a ≤ span P N Z := by
  have g := measureReal_mono (show Ioo a b ⊆ marks P N Z from fun y hy => h y hy.1 hy.2)
    (marks_fin _ _ _).ne
  rw [Real.volume_real_Ioo] at g
  exact (le_max_left _ _).trans g

theorem marks_cost (P N : Tiles) (Z c : ℝ) :
    Charge ((marks P N Z).indicator fun _ => c) (c*span P N Z) :=
  Charge.constant _ (marks_meas _ _ _) (marks_fin _ _ _) _

@[simp] theorem span_empty (P : Tiles) (Z : ℝ) : span P [] Z = 0 := by
  simp [span,marks]

end Universal
