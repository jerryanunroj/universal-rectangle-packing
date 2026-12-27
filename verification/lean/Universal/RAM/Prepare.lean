import Universal.RAM.Semantics

/-! # Building the read-only tables

This layer expands grid setup into four loops. They use increments,
doubling, real arithmetic and sequential writes. Division of a natural
index by two in the specifications is implemented by an auxiliary
table. None of these loops needs a floor instruction. -/

noncomputable section
namespace Universal.RAM
open Alg

/-- An address counter and a real counter, advanced in parallel. -/
inductive Count : ℕ → ℝ → Prop where
  | zero : Count 0 0
  | next {k : ℕ} {x : ℝ} : Count k x → Count (k+1) (x+1)

theorem count (n : ℕ) : Count n n := by
  induction n with
  | zero => simpa using Count.zero
  | succ n ih => simpa using ih.next

/-- Starting at (1,0), double the first counter and increment the
second until another doubling would exceed the input length. -/
inductive Doubles (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | stop {a i : ℕ} : n < a+a → Doubles n a i i 1
  | next {a i j k : ℕ} : a+a ≤ n → Doubles n (a+a) (i+1) j k → Doubles n a i j (k+1)

theorem doubles_from (n i : ℕ) (h : i ≤ Nat.log 2 n) :
    Doubles n (2^i) i (Nat.log 2 n) (Nat.log 2 n-i+1) := by
  rcases h.eq_or_lt with e|lt
  · subst i
    rw [Nat.sub_self]
    exact .stop (by simpa [pow_succ,mul_two] using Nat.lt_pow_succ_log_self (b := 2) (by decide) n)
  · have hn : n ≠ 0 := by rintro rfl; simp at lt
    have t := doubles_from n (i+1) lt
    have b := (Nat.pow_le_pow_right (by decide : 0 < 2) lt).trans (Nat.pow_log_le_self 2 hn)
    rw [pow_succ,mul_two] at t b
    rw [show Nat.log 2 n-i+1 = Nat.log 2 n-(i+1)+1+1 by omega]
    exact t.next b
termination_by Nat.log 2 n-i

/-- A stream of offsets produced with two registers by (a,b) ↦ (b,a+1).
Each output is written once into a preallocated array. -/
inductive Offsets : ℕ → ℕ → ℕ → Array ℕ → Prop where
  | start : Offsets 0 0 0 #[]
  | next {k a b : ℕ} {t : Array ℕ} : Offsets k a b t → Offsets (k+1) b (a+1) (t.push a)

def offsets : ℕ → Array ℕ
  | 0 => #[]
  | k+1 => (offsets k).push (k/2)

theorem offsets_loop (k : ℕ) : Offsets k (k/2) ((k+1)/2) (offsets k) := by
  induction k with
  | zero => simpa [offsets] using Offsets.start
  | succ k ih =>
    rw [show (k+1+1)/2 = k/2 + 1 by omega,offsets]
    exact ih.next

@[simp] theorem offsets_len (k : ℕ) : (offsets k).size = k := by
  induction k <;> simp [offsets, *]

@[simp] theorem offsets_get (k i : ℕ) (h : i < (offsets k).size) : (offsets k)[i] = i/2 := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    have hi : i < ((offsets k).push (k/2)).size := h
    change ((offsets k).push (k/2))[i]'hi = i/2
    by_cases t : i < (offsets k).size
    · rw [Array.getElem_push_lt t,ih]
    · have e : i = k := by simp only [offsets_len] at h t;omega
      subst i
      rw [Array.getElem_push,dite_eq_right t]

def seed : Model → ℝ → ℝ
  | .arithmetic, x => if x = 0 then 0 else 1/(8000*x)
  | .floor, x => if x = 0 then 0 else 1/(2000*x)

def advance : Model → ℝ → ℝ → ℝ
  | .arithmetic, _, x => x * (1 + 1/8000)
  | .floor, s, x => x + s

inductive Write (m : Model) (s : ℝ) : ℕ → ℝ → List ℝ → Prop where
  | stop {x : ℝ} : Write m s 0 x []
  | next {k : ℕ} {x : ℝ} {t : List ℝ} : Write m s k (advance m s x) t → Write m s (k+1) x (x :: t)

def values (m : Model) (n : ℕ) :=
  ladder (update m n) (point m n 0) (slots m n)

theorem write (m : Model) (n : ℕ) :
    Write m (seed m n) (slots m n) (seed m n) (values m n) := by
  have start : seed m n = point m n 0 := by
    cases m <;> by_cases h : n = 0 <;> simp [point,seed,h]
  have step (x : ℝ) : advance m (seed m n) x = update m n x := by
    cases m <;> by_cases h : n = 0 <;> simp [advance,update,ratio,seed,h]
  suffices ∀ k x, Write m (seed m n) k x (ladder (update m n) x k) by
    unfold values
    rw [← start]
    apply this
  intro k
  induction k with
  | zero => exact fun _ => .stop
  | succ k ih =>
    intro x
    apply Write.next
    rw [step];exact ih _

structure Tables where
  length : ℝ
  size : ℕ
  table : Array ℝ
  mid : Array ℕ

def tables (g : Config) : Tables :=
  ⟨g.n,slots g.m g.n,(values g.m g.n).toArray,offsets (slots g.m g.n)⟩

/-- The count is in fixed-size loop iterations. Each iteration has
bounded time and bounded allocation. We include the terminating
tests and the conversion from the sequential stream to an array. -/
inductive Prepare : Config → Tables → ℕ → Prop where
  | arithmetic {n j k m a b : ℕ} {x : ℝ} {v : List ℝ} {d : Array ℕ} :
    Count n x → Doubles n 1 0 j k → m = 8000*(j+14)+1 →
    Offsets m a b d → Write .arithmetic (seed .arithmetic x) m (seed .arithmetic x) v →
    Prepare (cfg .arithmetic n) ⟨x,m,v.toArray,d⟩ (n+k+3*m+6)
  | enhanced {n m a b : ℕ} {x : ℝ} {v : List ℝ} {d : Array ℕ} :
    Count n x → m = 2000*n+1 →
    Offsets m a b d → Write .floor (seed .floor x) m (seed .floor x) v →
    Prepare (cfg .floor n) ⟨x,m,v.toArray,d⟩ (n+3*m+6)

theorem prepare (g : Config) :
    ∃ t, Prepare g (tables g) t ∧ t ≤ 400000*(g.n+1) := by
  obtain ⟨m,n⟩ := g
  have b := slots_bound m n
  cases m
  · have d := doubles_from n 0 (Nat.zero_le _)
    simp only [pow_zero,Nat.sub_zero] at d
    refine ⟨_,.arithmetic (count n) d rfl (offsets_loop _) (write _ _),?_⟩
    have := Nat.log_le_self 2 n
    change n+(Nat.log 2 n+1)+3*slots .arithmetic n+6 ≤ 400000*(n+1)
    omega
  · refine ⟨_,.enhanced (count n) rfl (offsets_loop _) (write _ _),?_⟩
    change n+3*slots .floor n+6 ≤ 400000*(n+1)
    omega

end Universal.RAM
