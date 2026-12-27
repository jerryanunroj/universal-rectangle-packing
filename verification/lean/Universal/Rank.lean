import Universal.Basic

/-! # Deterministic linear selection

Two rounds of medians of triples give four witnesses on either side
of a sample. We discard incomplete triples. The small-input rule is
to take the first element. All ties stay at the pivot. -/

noncomputable section
namespace Universal.Alg

def less (x : ℝ) (l : List ℝ) := l.filter fun a => decide (a < x)
def more (x : ℝ) (l : List ℝ) := l.filter fun a => decide (x < a)

def mid (x y z : ℝ) := max (min x y) (min z (max x y))

def thirds : List ℝ → List ℝ
  | a :: b :: c :: l => mid a b c :: thirds l
  | _ => []

def ninths (l : List ℝ) := thirds (thirds l)

theorem thirds_len (l : List ℝ) : (thirds l).length = l.length / 3 := by
  induction l using thirds.induct with
  | case1 a b c l ih => rw [thirds,List.length_cons,ih]; simp; omega
  | case2 l h =>
    rw [thirds] <;> [skip; exact h]
    have : l.length < 3 := by
      match l with
      | [] | [_] | [_,_] => simp
      | _ :: _ :: _ :: _ => exact (h _ _ _ _ rfl).elim
    simp; omega

theorem ninths_len (l : List ℝ) : (ninths l).length = l.length / 9 := by
  rw [ninths,thirds_len,thirds_len,Nat.div_div_eq_div_mul]

@[simp] theorem less_cons (p x : ℝ) (l : List ℝ) :
    (less p (x :: l)).length = (if x < p then 1 else 0) + (less p l).length := by
  by_cases h : x < p <;> simp [less,h,Nat.add_comm]

@[simp] theorem more_cons (p x : ℝ) (l : List ℝ) :
    (more p (x :: l)).length = (if p < x then 1 else 0) + (more p l).length := by
  by_cases h : p < x <;> simp [more,h,Nat.add_comm]

theorem lengths (p : ℝ) (l : List ℝ) :
    (less p l).length + (more p l).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [less_cons,more_cons,List.length_cons]
    split_ifs <;> first | omega | linarith

theorem occurs {p : ℝ} {l : List ℝ} (a : (less p l).length + (more p l).length < l.length) :
    p ∈ l := by
  by_contra h
  induction l with
  | nil => simp at a
  | cons x l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [less_cons,more_cons,List.length_cons] at a
    apply ih _ h.2
    rcases lt_or_gt_of_ne h.1 with h|h
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le)] at a; omega
    rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le)] at a; omega

theorem mid_left (p a b c : ℝ) :
    (if a < p then 1 else 0) + (if b < p then 1 else 0) + (if c < p then 1 else 0) + 2 ≤
      3 + 2*(if mid a b c < p then 1 else 0) := by
  unfold mid
  grind

theorem mid_right (p a b c : ℝ) :
    (if p < a then 1 else 0) + (if p < b then 1 else 0) + (if p < c then 1 else 0) + 2 ≤
      3 + 2*(if p < mid a b c then 1 else 0) := by
  unfold mid
  grind

theorem thirds_bound (p : ℝ) (l : List ℝ) :
    (less p l).length + 2*(thirds l).length ≤ l.length + 2*(less p (thirds l)).length ∧
    (more p l).length + 2*(thirds l).length ≤ l.length + 2*(more p (thirds l)).length := by
  induction l using thirds.induct with
  | case1 a b c l ih =>
    rw [thirds]
    simp only [less_cons,more_cons,List.length_cons]
    have l₁ := mid_left p a b c
    have l₂ := mid_right p a b c
    omega
  | case2 l h =>
    have le := lengths p l
    rw [thirds] <;> [skip; exact h]
    simp [show less p [] = [] from rfl,show more p [] = [] from rfl]
    omega

theorem sample (p : ℝ) (l : List ℝ)
    (lo : 2 * (less p (ninths l)).length ≤ (ninths l).length)
    (hi : 2 * (more p (ninths l)).length ≤ (ninths l).length) :
    (less p l).length + 2*(ninths l).length ≤ l.length ∧
    (more p l).length + 2*(ninths l).length ≤ l.length := by
  have a := thirds_bound p l
  have b := thirds_bound p (thirds l)
  unfold ninths at *
  omega

theorem nested_less {x p : ℝ} (h : x < p) (l : List ℝ) :
    (less x (less p l)).length = (less x l).length ∧
    (more x l).length + (less p l).length = (more x (less p l)).length + l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    rw [List.length_cons,more_cons,less_cons]
    rcases lt_or_ge a p with ha|ha
    · rw [show less p (a :: l) = a :: less p l by simp [less,ha],less_cons,List.length_cons,more_cons]
      omega
    · rw [show less p (a :: l) = less p l by simp [less,not_lt.mpr ha],
        ite_eq_left (h.trans_le ha),ite_eq_right (not_lt.mpr (h.le.trans ha))]
      omega

theorem nested_more {x p : ℝ} (h : p < x) (l : List ℝ) :
    (more x (more p l)).length = (more x l).length ∧
    (less x l).length + (more p l).length = (less x (more p l)).length + l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    rw [List.length_cons,less_cons,more_cons]
    rcases lt_or_ge p a with ha|ha
    · rw [show more p (a :: l) = a :: more p l by simp [more,ha],more_cons,List.length_cons,less_cons]
      omega
    · rw [show more p (a :: l) = more p l by simp [more,not_lt.mpr ha],
        ite_eq_left (ha.trans_lt h),ite_eq_right (not_lt.mpr (ha.trans h.le))]
      omega

/-- Work counts a fixed allowance per record for the two sampling
passes, two filters, lengths, and tests. Both recursive calls are charged. -/
structure Rank (l : List ℝ) (i : ℕ) where
  val : ℝ
  lt : (less val l).length ≤ i
  gt : (more val l).length + i < l.length
  work : ℕ
  bound : work ≤ 1000 * l.length

theorem Rank.mem {l : List ℝ} {i : ℕ} (r : Rank l i) : r.val ∈ l :=
  occurs (by have := r.lt; have := r.gt; omega)

structure PivotKey (l : List ℝ) where
  val : ℝ
  work : ℕ
  bound : work ≤ 1000*(ninths l).length
  cut : (less val l).length + max 1 (2*(ninths l).length) ≤ l.length ∧
        (more val l).length + max 1 (2*(ninths l).length) ≤ l.length

def tinyPivot (l : List ℝ) (h : 0 < l.length) (hs : (ninths l).length = 0) :
    PivotKey l := by
  match l with
  | [] => simp at h
  | x :: xs =>
    refine ⟨x,0,Nat.zero_le _,?_⟩
    have t := lengths x xs
    simp only [less_cons,more_cons,lt_self_iff_false,ite_false,hs,List.length_cons]
    omega

def sampledPivot (l : List ℝ) (h : 0 < (ninths l).length)
    (r : Rank (ninths l) ((ninths l).length/2)) : PivotKey l := by
  refine ⟨r.val,r.work,r.bound,?_⟩
  have := r.lt
  have := r.gt
  have g := sample r.val l (by omega) (by omega)
  omega

theorem decrease {l : List ℝ} (r : PivotKey l) (k : ℕ)
    (h : k + max 1 (2*(ninths l).length) ≤ l.length) :
    k < l.length ∧ 40*l.length + r.work + 1000*k ≤ 1000*l.length := by
  have := r.bound
  have := ninths_len l
  omega

def rankStep (l : List ℝ) (i : ℕ) (hi : i < l.length) (next : ∀ a : List ℝ, a.length < l.length → ∀ j, j < a.length → Rank a j) : Rank l i := by
  let p : PivotKey l :=
    if h : 0 < (ninths l).length then
      sampledPivot l h (next (ninths l) (by rw [ninths_len]; omega) ((ninths l).length/2) (by omega))
    else tinyPivot l (by omega) (by omega)
  let a := less p.val l
  let b := more p.val l
  have h₁ := decrease p a.length p.cut.1
  have h₂ := decrease p b.length p.cut.2
  if h : i < a.length then
    let r := next a h₁.1 i h
    have hx : r.val < p.val := of_decide_eq_true (List.mem_filter.mp r.mem).2
    have t := nested_less hx l
    have c := r.lt
    have d := r.gt
    refine ⟨r.val,?_,?_,40*l.length+p.work+r.work,?_⟩
    · exact t.1 ▸ c
    · unfold a at c d; omega
    · exact le_trans (Nat.add_le_add_left r.bound _) h₁.2
  else if k : l.length ≤ b.length+i then
    let j := b.length+i-l.length
    have hj : j < b.length := by unfold j; omega
    let r := next b h₂.1 j hj
    have hx : p.val < r.val := of_decide_eq_true (List.mem_filter.mp r.mem).2
    have t := nested_more hx l
    have c := r.lt
    have d := r.gt
    refine ⟨r.val,?_,?_,40*l.length+p.work+r.work,?_⟩
    · unfold j at c d; change (more r.val b).length = (more r.val l).length ∧ (less r.val l).length + b.length = (less r.val b).length + l.length at t; omega
    · unfold j at c d; change (more r.val b).length = (more r.val l).length ∧ (less r.val l).length + b.length = (less r.val b).length + l.length at t; omega
    · exact le_trans (Nat.add_le_add_left r.bound _) h₂.2
  else
    exact ⟨p.val,le_of_not_gt h,lt_of_not_ge k,40*l.length+p.work,by omega⟩

def rank (l : List ℝ) (i : ℕ) (hi : i < l.length) : Rank l i :=
  rankStep l i hi (fun a _ j hj => rank a j hj)
termination_by l.length

end Universal.Alg
