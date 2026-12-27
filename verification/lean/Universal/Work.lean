import Universal.Sweep
import Universal.Batch
import Universal.Triangle
import Universal.Overflow

/-! # Charging the high-level RAM operations

One tick pays for a bounded record operation (including real arithmetic
and tests). In the space estimate we may retain every ordinary record
ever allocated. Table probes are counted separately; the bisection loop
needs just two indices in addition to its query, table, and counter.

We use a coarse common bound per phase. In particular a bounded number
of scans, up to one per nonthin piece, is *linear* with a large constant.
The second index is the size of the original input and the third is a
static upper bound on the number of phases. -/

noncomputable section
namespace Universal.Alg

abbrev limit : ℕ := 1000000
def Thin (p : Tile) := p.w ≤ ε
def Solid (l : Tiles) := ∀ p ∈ l, ε < p.w
def Few (l : Tiles) := l.length ≤ limit

theorem count_solid {l : Tiles} (h : Solid l) (hv : ∀ p ∈ l, p.w ≤ p.h)
    (ha : area l ≤ 1) : Few l := by
  have lb : (l.length:ℝ)*ε^2 ≤ area l := by
    clear ha
    induction l with
    | nil => simp
    | cons p t ih =>
      have hp := h p (by simp)
      have eq := hv p (by simp)
      have hx := ih (fun q hq => h _ (.tail _ hq)) (fun q hq => hv _ (.tail _ hq))
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,area_cons,Tile.area]
      linarith only [hx,mul_le_mul hp.le (hp.le.trans eq) eps_pos.le p.wn]
  rw [ε] at lb
  have : (l.length:ℝ) ≤ 1000000 := by linarith only [lb,ha]
  unfold Few limit
  exact_mod_cast this

variable {M : Model} {n j k : ℕ} {P : Tiles} {α β : Type}

def quota (n : ℕ) := 200000000 * (n+1)

structure Bill (M : Model) (n k : ℕ) where
  ticks : ℕ
  probes : ℕ
  linear : ticks ≤ k * quota n
  lookup : probes ≤ 18*rate M n*(k*(n+1))

structure Job (M : Model) (n k : ℕ) (α : Type) where
  val : α
  bill : Bill M n k

namespace Bill

def ticksOnly (u : ℕ) (h : u ≤ quota n) : Bill M n 1 :=
  ⟨u,0,by rw [one_mul];exact h,Nat.zero_le _⟩

def scans (M : Model) (n : ℕ) (k : ℕ) (h : k ≤ 10000 := by decide) : Bill M n 1 :=
  ticksOnly (k*(n+1)) (Nat.mul_le_mul_right _ (h.trans (by decide)))

def plus (a : Bill M n j) (b : Bill M n k) : Bill M n (j+k) :=
  ⟨a.ticks+b.ticks,a.probes+b.probes,by rw [add_mul];exact Nat.add_le_add a.linear b.linear,
    by rw [add_mul,mul_add];exact Nat.add_le_add a.lookup b.lookup⟩

def up (a : Bill M n j) (h : j ≤ k := by decide) : Bill M n k :=
  ⟨a.ticks,a.probes,a.linear.trans (Nat.mul_le_mul_right _ h),
    a.lookup.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))⟩

def time (a : Bill M n j) := a.ticks+a.probes
def space (a : Bill M n j) := a.ticks+10

theorem time_bound (a : Bill M n j) :
    a.time ≤ (200000000+18)*j*(n+1)*rate M n := by
  have h := Nat.mul_le_mul_left a.ticks (rate_pos M n)
  have t := (Nat.mul_le_mul_right (rate M n) a.linear)
  unfold time
  unfold quota at t
  linarith only [t,h,a.lookup]

theorem space_bound (a : Bill M n j) :
    a.space ≤ (200000000*j+10)*(n+1) := by
  have h := a.linear
  unfold space
  unfold quota at h
  linarith only [h,Nat.zero_le n]

end Bill

def Job.up (a : Job M n j α) (h : j ≤ k := by decide) : Job M n k α :=
  ⟨a.val,a.bill.up h⟩

def Batch.bill {c : ℝ} {wide : Bool} (a : Batch M n c wide P) (h : P.length ≤ n) :
    Bill M n 1 :=
  ⟨a.ticks,a.tests,by
    have := a.storage
    have := slots_bound M n
    unfold quota
    omega,
    a.comparisons.trans (Nat.mul_le_mul_left _ (by omega))⟩

def Bands.bill {v : List ℝ} (a : Bands P v) (h : P.length ≤ n) (hv : v.length ≤ limit) :
    Bill M n 1 :=
  Bill.ticksOnly a.work (a.bound.trans (by
    have t := Nat.mul_le_mul (Nat.mul_le_mul_left 100 (Nat.add_le_add_right h 1))
      (Nat.add_le_add_right hv 1)
    exact t.trans (by unfold quota limit;omega)))

def sweepBill {D B u : ℝ} {s : Items} {i : Item} {slow : Bool}
    {o : slow = false → Desc Tile.h P}
    (w : Sweep (Cursor.start P slow D o) B u i s) (h : P.length ≤ n)
    (l : s.length ≤ n) (small : slow = true → s.length ≤ limit) : Bill M n 1 := by
  refine Bill.ticksOnly w.work (w.time.trans ?_)
  change P.length + _ ≤ _
  cases slow with
  | false => simp only [extra,Bool.false_eq_true,ite_false,add_zero,quota];omega
  | true =>
    have b := Nat.mul_le_mul (Nat.add_le_add_right (small rfl) 1) (Nat.add_le_add_left h 30)
    simp only [extra,ite_true,limit,quota] at *
    omega

def Cut.bill {c : ℝ} (a : Cut P c) (h : P.length ≤ n) : Bill M n 1 :=
  Bill.ticksOnly a.work (a.bound.trans (by unfold quota;omega))

def Turn.bill {c m : ℝ} (a : Turn P c m) (h : P.length ≤ n) : Bill M n 1 :=
  Bill.ticksOnly a.work (a.bound.trans (by unfold quota;omega))

end Universal.Alg
