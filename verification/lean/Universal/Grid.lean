import Universal.Lookup

/-! # Two grids for rounding

The finest grid is used only in the model with floor. On the other
grid 8000 multiplications always more than double a positive value. -/

noncomputable section
namespace Universal.Alg

inductive Model
  | arithmetic
  | floor

def ε : ℝ := 1 / 1000

theorem eps_pos : 0 < ε := by norm_num [ε]

def ratio : ℝ := 1 + 1/8000

def slots : Model → ℕ → ℕ
  | .arithmetic, n => 8000 * (Nat.log 2 n + 14) + 1
  | .floor, n => 2000*n + 1

def rate : Model → ℕ → ℕ
  | .arithmetic, n => 1 + Nat.log 2 (Nat.log 2 n + 1)
  | .floor, _ => 1

def point : Model → ℕ → ℕ → ℝ
  | .arithmetic, n, i => ratio^i / (8000*n)
  | .floor, n, i => (i+1:ℝ) / (2000*n)

def update : Model → ℕ → ℝ → ℝ
  | .arithmetic, _, x => x*ratio
  | .floor, n, x => x + 1/(2000*n)

def error : Model → ℕ → ℝ → ℝ
  | .arithmetic,n,x => x/8000 + 1/(8000*n)
  | .floor,n,_ => 1/(2000*n)

variable {M : Model} {n : ℕ}

theorem rate_pos (M : Model) (n : ℕ) : 1 ≤ rate M n := by cases M <;> simp [rate]

theorem slots_pos (M : Model) (n : ℕ) : 0 < slots M n := by cases M <;> simp [slots]
theorem slots_bound (M : Model) (n : ℕ) : slots M n ≤ 120000*(n+1) := by
  have := Nat.log_le_self 2 n
  cases M <;> simp only [slots] <;> omega

theorem search_bound (n : ℕ) :
    bits (slots .arithmetic n - 1) ≤ 18 * rate .arithmetic n := by
  let q := Nat.log 2 n + 1
  have hx := Nat.lt_pow_succ_log_self (b := 2) (by decide) q
  have h : slots .arithmetic n - 1 < 2^(Nat.log 2 q+1+17) := by
    rw [pow_add,show 2^17 = (131072 : ℕ) by norm_num]
    change q < 2^(Nat.log 2 q+1) at hx
    have hq : q = Nat.log 2 n + 1 := rfl
    simp only [slots]
    omega
  have := Nat.log_lt_of_lt_pow' (by omega) h
  change bits _ ≤ 18*(1+Nat.log 2 q)
  unfold bits
  split <;> omega

theorem ratio_gt : 1 < ratio := by norm_num [ratio]

theorem last_high (n : ℕ) (hn : 0 < n) : 1 ≤ point .arithmetic n (slots .arithmetic n - 1) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hr : (2:ℝ) ≤ ratio^8000 := by
    have b := one_add_mul_le_pow (a := (1:ℝ)/8000) (by norm_num) 8000
    exact le_trans (by norm_num) b
  have ht := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  have hv : (n:ℝ) < 2^(Nat.log 2 n + 1) := by exact_mod_cast ht
  simp only [point,slots,Nat.add_sub_cancel]
  rw [pow_mul,one_le_div (by positivity)]
  apply le_trans _ (pow_le_pow_left₀ (by norm_num) hr _)
  rw [show Nat.log 2 n+14 = Nat.log 2 n+1+13 by omega,pow_add,show (2:ℝ)^13 = 8192 by norm_num]
  linarith only [hp,hv]

theorem point_next (M : Model) (n i : ℕ) :
    point M n (i+1) = update M n (point M n i) := by
  cases M <;> simp only [point,update,Nat.cast_add,Nat.cast_one,pow_succ] <;> ring

theorem point_mono (M : Model) (n : ℕ) : Monotone (point M n) := by
  intro i j hij
  cases M
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ ratio_gt.le hij) (by positivity)
  · simp only [point]
    gcongr

structure Grid (M : Model) (n : ℕ) where
  npos : 0 < n
  vals : Array ℝ
  size : vals.size = slots M n
  spec : ∀ i, ∀ h : i < vals.size, vals[i] = point M n i

def grid (M : Model) (n : ℕ) (hn : 0 < n) : Grid M n := by
  let v := ladder (update M n) (point M n 0) (slots M n)
  refine ⟨hn,v.toArray,by simp [v],?_⟩
  intro i hi
  rw [List.getElem_toArray]
  simpa only [zero_add] using ladder_value _ _ (slots M n) (point_next M n) 0 i
    (by simpa [v] using hi)

end Universal.Alg
