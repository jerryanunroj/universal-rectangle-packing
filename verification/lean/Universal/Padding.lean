import Universal.Round

/-! # Area error, including the case when both sides grow -/

noncomputable section
namespace Universal.Alg

structure Item where
  p : Tile
  q : Tile
  wide : p.w ≤ q.w
  high : p.h ≤ q.h

abbrev Items := List Item
def raw (s : Items) := s.map Item.p
def pads (s : Items) := s.map Item.q

variable {M : Model} {n : ℕ} {i : Item} {s t : Items} {p : Tile}

@[simp] theorem raw_nil : raw [] = [] := rfl
@[simp] theorem raw_cons : raw (i :: s) = i.p :: raw s := rfl
@[simp] theorem raw_append : raw (s ++ t) = raw s ++ raw t := List.map_append
@[simp] theorem raw_length : (raw s).length = s.length := List.length_map _
@[simp] theorem pads_nil : pads [] = [] := rfl
@[simp] theorem pads_cons : pads (i :: s) = i.q :: pads s := rfl
@[simp] theorem pads_append : pads (s ++ t) = pads s ++ pads t := List.map_append
@[simp] theorem pads_length : (pads s).length = s.length := List.length_map _

def unchanged (p : Tile) : Item := ⟨p,p,le_rfl,le_rfl⟩
@[simp] theorem raw_unchanged (l : Tiles) : raw (l.map unchanged) = l := by
  simp [raw,Function.comp_def,unchanged]
@[simp] theorem pads_unchanged (l : Tiles) : pads (l.map unchanged) = l := by
  simp [pads,Function.comp_def,unchanged]

def Fair (M : Model) (n : ℕ) (i : Item) :=
  i.q.w ≤ 1 ∧ i.q.h ≤ 1 ∧
  i.q.w ≤ i.p.w + error M n i.p.w ∧ i.q.h ≤ i.p.h + error M n i.p.h

def slope : Model → ℝ
  | .floor => 0
  | .arithmetic => 1/2000

theorem slope_bounds (M : Model) : 0 ≤ slope M ∧ slope M ≤ ε := by
  cases M <;> norm_num [slope,ε]

theorem Fair.area (f : Fair M n i) :
    i.q.area ≤ i.p.area + slope M * i.p.area + (ε-slope M)/n := by
  obtain ⟨w,h,f₁,f₂⟩ := f
  have a := mul_le_mul_of_nonneg_right f₁ i.p.hn
  have b := mul_le_mul_of_nonneg_left f₂ i.q.wn
  have c := i.high.trans h
  unfold Tile.area
  cases M with
  | floor =>
    simp only [error] at a b
    have c' := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 1/(2000*n)) c
    have w' := mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 1/(2000*n)) w
    rw [ε,slope]
    simp only [div_eq_mul_inv,mul_inv_rev] at *
    linarith only [a,b,c',w']
  | arithmetic =>
    simp only [error] at a b
    have c' := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 1/(8000*n)) c
    have w' := mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 1/(8000*n)) w
    have ap := mul_nonneg i.p.wn i.p.hn
    rw [ε,slope]
    simp only [div_eq_mul_inv,mul_inv_rev] at *
    linarith only [a,b,c',w',ap,show (0:ℝ) ≤ (n:ℝ)⁻¹ by positivity]

theorem pad_budget (h : ∀ i ∈ s, Fair M n i) :
    area (pads s) ≤ area (raw s) + slope M * area (raw s) + s.length*((ε-slope M)/n) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.forall_mem_cons] at h
    simp only [raw_cons,pads_cons,area_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih h.2,h.1.area]

theorem round_budget (hn : 0 < n) (h : ∀ i ∈ s, Fair M n i)
    (hl : s.length ≤ n) (ha : area (raw s) ≤ 1) : area (pads s) ≤ area (raw s) + ε := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨sp,sl⟩ := slope_bounds M
  have h₁ := mul_le_of_le_one_right sp ha
  have h₂ := mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (s.length:ℝ) ≤ n)
    (div_nonneg (sub_nonneg.mpr sl) npos.le)
  rw [mul_div_cancel₀ _ npos.ne'] at h₂
  linarith only [pad_budget h,h₁,h₂]

end Universal.Alg
