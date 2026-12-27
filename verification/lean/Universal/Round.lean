import Universal.Grid
import Universal.Pieces

/-! # Rounding a side with or without floor -/

noncomputable section
namespace Universal.Alg

variable {M : Model} {n : ℕ}

structure Index (M : Model) (n : ℕ) (x : ℝ) where
  i : ℕ
  valid : i < slots M n
  val : ℝ
  spec : val = point M n i
  up : x ≤ val
  extra : val ≤ x + error M n x
  probes : ℕ
  bound : probes ≤ 18*rate M n

theorem floor_domain {x : ℝ} (n : ℕ) (hx : 0 < x) (hx' : x ≤ 1) :
    0 ≤ 2000 * (n:ℝ) * x ∧ 2000 * (n:ℝ) * x ≤ 2000 * n :=
  ⟨by positivity,mul_le_of_le_one_right (by positivity) hx'⟩

def direct (g : Grid .floor n) (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) :
    Index .floor n x := by
  have hn := g.npos
  have hd : (0:ℝ) < 2000*n := by positivity
  let y := 2000*(n:ℝ)*x
  let i := ⌊y⌋₊
  have hy := floor_domain n hx hx'
  have hi : i < slots .floor n := by
    have h : (i:ℝ) ≤ 2000*n := (Nat.floor_le hy.1).trans hy.2
    exact Nat.lt_succ_of_le (by exact_mod_cast h)
  have v : i < g.vals.size := by rwa [g.size]
  refine ⟨i,hi,g.vals[i],g.spec i v,?_,?_,0,Nat.zero_le _⟩
  · rw [g.spec,point,le_div_iff₀ hd,mul_comm]
    exact (Nat.lt_floor_add_one y).le
  · rw [g.spec,point,error,div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne',mul_comm x]
    exact add_le_add_left (Nat.floor_le hy.1) _

def found (g : Grid .arithmetic n) (x : ℝ) (hx : 0 < x)
    (s : Seek g.vals x) (time : s.probes ≤ 18*rate .arithmetic n) : Index .arithmetic n x := by
  refine ⟨s.index,by rw [← g.size]; exact s.valid,g.vals[s.index]'s.valid,
    g.spec _ _,s.above,?_,s.probes,time⟩
  · have hn := g.npos
    rw [g.spec,error]
    cases e : s.index with
    | zero =>
      simp only [point,pow_zero]
      linarith
    | succ j =>
      have hj : j < g.vals.size := by have := s.valid; omega
      have h := s.before j e.symm hj
      rw [g.spec] at h
      rw [point_next,update,ratio]
      linarith only [h,show (0:ℝ) ≤ 1/(8000*n) by positivity]

def searchTable (g : Grid .arithmetic n) (x : ℝ) (hx : 0 < x)
    (m : ℕ) (hm : m < g.vals.size) (hi : x ≤ g.vals[m])
    (time : bits m ≤ 18*rate .arithmetic n) : Index .arithmetic n x := by
  let t := bisect g.vals x 0 m 0 (Nat.zero_le _) hm (by simp) hi
  exact found g x hx t.val (le_trans t.property (by rw [zero_add,Nat.sub_zero];exact time))

def geometric (g : Grid .arithmetic n) (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) :
    Index .arithmetic n x := by
  let m := slots .arithmetic n - 1
  have hm : m < g.vals.size := by
    rw [g.size]; unfold m; have := slots_pos .arithmetic n; omega
  have hi : x ≤ g.vals[m] := by rw [g.spec]; exact hx'.trans (last_high n g.npos)
  exact searchTable g x hx m hm hi (search_bound n)

def locate (g : Grid M n) (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) : Index M n x :=
  match M with
  | .floor => direct g x hx hx'
  | .arithmetic => geometric g x hx hx'

theorem error_nn (M : Model) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ error M n x := by cases M <;> simp only [error] <;> positivity

theorem error_mono (M : Model) (n : ℕ) : Monotone (error M n) := by
  intro x y h
  cases M <;> simp only [error] <;> first | exact le_rfl | gcongr

theorem max_extra (M : Model) (n : ℕ) {x y z : ℝ}
    (hy : 0 ≤ y) (h : x ≤ y) (he : z ≤ x + error M n x) :
    max y z ≤ y + error M n y :=
  max_le (le_add_of_nonneg_right (error_nn M n hy))
    (he.trans (add_le_add h (error_mono M n h)))

end Universal.Alg
