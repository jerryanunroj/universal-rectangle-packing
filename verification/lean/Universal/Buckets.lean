import Universal.Padding

/-! # Linear bucket sort

The only update is to one array cell with a new linked-list head.
The table is threaded linearly. Emptying the table visits each cell
and each stored record once. -/

namespace Universal.Alg

variable {α : Type} {m : ℕ} {key : α → Fin m} {l : List α}

theorem insert_bucket (t : List (List α)) (j : ℕ) (x : α) (h : j < t.length) :
    (t.set j (x :: t[j])).flatten.Perm (x :: t.flatten) := by
  induction t generalizing j with
  | nil => simp at h
  | cons a t ih =>
    cases j with
    | zero => exact List.Perm.refl _
    | succ j =>
      simp only [List.set_cons_succ,List.getElem_cons_succ,List.flatten_cons]
      exact ((ih j (by simpa using h)).append_left a).trans List.perm_middle

structure Buckets (key : α → Fin m) (l : List α) where
  data : Array (List α)
  size : data.size = m
  perm : data.toList.flatten.Perm l
  cell : ∀ i, ∀ h : i < data.size, ∀ x ∈ data[i], (key x).val = i

def Buckets.empty (key : α → Fin m) : Buckets key [] := by
  refine ⟨Array.replicate m [],by simp,by simp,?_⟩
  intro i hi x hx
  simp at hx

def Buckets.put (t : Buckets key l) (x : α) : Buckets key (x :: l) := by
  let j := (key x).val
  have hj : j < t.data.size := by rw [t.size]; exact (key x).isLt
  refine ⟨t.data.set j (x :: t.data[j]),by rw [Array.size_set,t.size],?_,?_⟩
  · have g := insert_bucket t.data.toList j x (by simpa using hj)
    rw [Array.getElem_toList] at g
    rw [Array.toList_set]
    exact g.trans (t.perm.cons x)
  · intro i hi y hy
    rw [Array.getElem_set] at hy
    split at hy
    · rename_i e
      subst i
      rcases List.mem_cons.mp hy with rfl | h
      · exact rfl
      exact t.cell j hj y h
    · exact t.cell i _ y hy

def fill (key : α → Fin m) : (l : List α) → Buckets key l
  | [] => Buckets.empty key
  | x :: xs => (fill key xs).put x

theorem Buckets.order (t : Buckets key l) :
    t.data.toList.flatten.Pairwise (fun a b => (key a).val ≤ (key b).val) := by
  rw [List.pairwise_flatten]
  constructor
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
    rw [Array.getElem_toList]
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb _
    exact le_of_eq ((t.cell i _ _ (List.getElem_mem ha)).trans
      (t.cell i _ _ (List.getElem_mem hb)).symm)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij x hx y hy
    rw [Array.getElem_toList] at hx hy
    rw [t.cell _ _ _ hx,t.cell _ _ _ hy]
    exact hij.le

structure Ordered (key : α → Fin m) (l : List α) where
  data : List α
  perm : data.Perm l
  order : data.Pairwise fun a b => (key b).val ≤ (key a).val
  visits : ℕ
  bound : visits ≤ 5*(m+l.length)

def bucketSort (key : α → Fin m) (l : List α) : Ordered key l := by
  let t := fill key l
  let v := t.data.toList.flatten
  have ht : v.length = l.length := t.perm.length_eq
  refine ⟨v.reverse,(List.reverse_perm v).trans t.perm,?_,
    m+l.length+t.data.size+v.length+v.length,by rw [ht,t.size];omega⟩
  rw [List.pairwise_reverse]
  exact t.order

end Universal.Alg
