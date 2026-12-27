import Universal.Basic
import Mathlib.Data.Nat.Log

/-! # Searches in a real RAM table

The two indices delimit a closed interval. In the arithmetic model
the only data-dependent test on reals compares a table entry and a
side. The counter is an accumulator, so the loop has constant live
storage in addition to the input table. -/

noncomputable section
namespace Universal.Alg

def bits (d : ℕ) := if d = 0 then 0 else Nat.log 2 d + 1

theorem bits_half {d e : ℕ} (hd : 0 < d) (he : e ≤ d/2) :
    bits e + 1 ≤ bits d := by
  rw [bits,bits,ite_eq_right hd.ne']
  split
  · omega
  have hm := Nat.log_mono_right (b := 2) he
  rw [Nat.log_div_base] at hm
  have hp := Nat.log_pos (b := 2) (n := d) (by decide) (by omega)
  omega

structure Seek (t : Array ℝ) (x : ℝ) where
  index : ℕ
  valid : index < t.size
  above : x ≤ t[index]
  before : ∀ j, j+1 = index → ∀ h : j < t.size, t[j] < x
  probes : ℕ

def bisectStep (t : Array ℝ) (x : ℝ) (a b paid : ℕ) (ord : a ≤ b) (inside : b < t.size)
    (left : ∀ j, j+1 = a → ∀ h : j < t.size, t[j] < x) (right : x ≤ t[b])
    (again : ∀ (i j u : ℕ), j-i < b-a → ∀ (_o : i ≤ j) (h : j < t.size),
      (∀ k, k+1 = i → ∀ p : k < t.size, t[k] < x) → x ≤ t[j] →
      {s : Seek t x // s.probes ≤ u + bits (j-i)}) :
    {s : Seek t x // s.probes ≤ paid + bits (b-a)} := by
  if h : a = b then
    subst a
    exact ⟨⟨b,inside,right,left,paid⟩,Nat.le_add_right _ _⟩
  else
    let m := a+(b-a)/2
    have hlo : a ≤ m := by unfold m; omega
    have hhi : m < b := by unfold m; omega
    have good : m < t.size := hhi.trans inside
    if yes : x ≤ t[m] then
      let r := again a m (paid+1) (by omega) hlo good left yes
      refine ⟨r.val,?_⟩
      have := r.property
      have := bits_half (d := b-a) (e := m-a) (by omega) (by unfold m; omega)
      omega
    else
      have lt : ∀ j, j+1 = m+1 → ∀ h : j < t.size, t[j] < x := by
        intro j hj _
        cases Nat.succ.inj hj
        exact lt_of_not_ge yes
      let r := again (m+1) b (paid+1) (by omega) hhi inside lt right
      refine ⟨r.val,?_⟩
      have := r.property
      have := bits_half (d := b-a) (e := b-(m+1)) (by omega) (by unfold m; omega)
      omega

def bisect (t : Array ℝ) (x : ℝ) (a b paid : ℕ) (ord : a ≤ b) (inside : b < t.size)
    (left : ∀ j, j+1 = a → ∀ h : j < t.size, t[j] < x) (right : x ≤ t[b]) :
    {s : Seek t x // s.probes ≤ paid + bits (b-a)} := 
  bisectStep t x a b paid ord inside left right
    (fun i j u _ o h lo hi => bisect t x i j u o h lo hi)
termination_by b-a

/-- Computing a progression by successive arithmetic operations. -/
def ladder (f : ℝ → ℝ) (s : ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 => s :: ladder f (f s) n

@[simp] theorem ladder_length (f : ℝ → ℝ) (s : ℝ) (n : ℕ) :
    (ladder f s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [ladder,List.length_cons,ih]

theorem ladder_value (f : ℝ → ℝ) (g : ℕ → ℝ) (n : ℕ)
    (next : ∀ i, g (i+1) = f (g i)) (k j : ℕ) (hj : j < (ladder f (g k) n).length) :
    (ladder f (g k) n)[j] = g (k+j) := by
  induction n generalizing k j with
  | zero => simp at hj
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [ladder,List.getElem_cons_succ,← next]
      rw [ih,show k+1+j = k+(j+1) by omega]

end Universal.Alg
