import Universal.Output

/-! # The asymptotic statement of Proposition 2

A single program, one time bound with arithmetic, and one common
linear bound for time with floor and for space in both models.
We express the asymptotics with the natural logarithm. The finite
bounds in Output also hold on the empty input. -/

noncomputable section
open Filter Asymptotics
namespace Universal.Article
open Alg RAM

theorem log_nat_bound {n : ℕ} (h : n ≠ 0) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at a
  have b : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [a]
  have e := Real.log_le_log (by positivity : (0:ℝ) < 2^Nat.log 2 n)
    (show (2:ℝ)^Nat.log 2 n ≤ n by exact_mod_cast Nat.pow_log_le_self 2 h)
  rw [Real.log_pow] at e
  linarith only [e,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]

theorem rate_bound {n : ℕ} (h : n ≠ 0)
    (r : 1 ≤ Real.log n) (q : 1 ≤ Real.log (Real.log n)) :
    (rate .arithmetic n : ℝ) ≤ 7 * Real.log (Real.log n) := by
  have a : ((Nat.log 2 n+1 : ℕ) : ℝ) ≤ 3*Real.log n := by
    push_cast
    linarith only [log_nat_bound h,r]
  have l := Real.log_le_log (by positivity) a
  rw [Real.log_mul (by norm_num) (by linarith only [r])] at l
  have c := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  simp only [rate,Nat.cast_add,Nat.cast_one]
  have b := log_nat_bound (Nat.succ_ne_zero (Nat.log 2 n))
  linarith only [b,c,l,q]

def linear (K n : ℕ) : ℝ := ↑(K*(n+1))
def ordinary (K n : ℕ) : ℝ := ↑(K*(n+1)*rate .arithmetic n)

theorem linear_bound (K : ℕ) :
    linear K =O[atTop] (fun n : ℕ => (n:ℝ)) := by
  apply IsBigO.of_bound (2*K)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold linear
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) K)]

theorem ordinary_bound (K : ℕ) :
    ordinary K =O[atTop] (fun n : ℕ => n * Real.log (Real.log n)) := by
  apply IsBigO.of_bound (14*K)
  have t : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,t.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp t).eventually (eventually_ge_atTop 1)] with n hn h h'
  change 1 ≤ Real.log (Real.log n) at h'
  have b : (n:ℝ)+1 ≤ 2*n := by linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have m : (0:ℝ) ≤ Real.log (Real.log n) := zero_le_one.trans h'
  unfold ordinary
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  push_cast
  apply (mul_le_mul (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) K))
    (rate_bound (by omega : n ≠ 0) h h') (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

/-- Each output consists of genuine labelled placements. Both bounds
are uniform over the unsorted input of a given length. -/
def BoundFor (p : Code Tiles Plot) (m : Model) (T S : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (w h : Fin n → ℝ) (v : ∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1),
    ∑ i, w i*h i ≤ 1 →
    let input := List.ofFn (fun i : Fin n => Tile.mk (w i) (h i) (v i).1 (v i).2.2.1 i.val)
    ∃ y t s, Executes (cfg m n) p input y t s ∧ Realizes w h y ∧ (t:ℝ) ≤ T n ∧ (s:ℝ) ≤ S n

theorem proposition_two :
    ∃ (p : Code Tiles Plot) (T L : ℕ → ℝ),
      T =O[atTop] (fun n : ℕ => n * Real.log (Real.log n)) ∧
      L =O[atTop] (fun n : ℕ => (n:ℝ)) ∧
      BoundFor p .arithmetic T L ∧ BoundFor p .floor L L := by
  obtain ⟨p,K,r⟩ := construction
  refine ⟨p,ordinary K,linear K,ordinary_bound K,linear_bound K,?_,?_⟩
  · intro n w h v b
    obtain ⟨y,t,s,u,f,a,c⟩ := r .arithmetic n w h v b
    exact ⟨y,t,s,u,f,Nat.cast_le.mpr a,Nat.cast_le.mpr c⟩
  · intro n w h v b
    obtain ⟨y,t,s,u,f,a,c⟩ := r .floor n w h v b
    exact ⟨y,t,s,u,f,Nat.cast_le.mpr (by simpa using a),Nat.cast_le.mpr c⟩

end Universal.Article
