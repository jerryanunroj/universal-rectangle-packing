import Universal.RAM.Walk

/-! # A counting sort trace

The array has exactly m buckets. Unwinding the input stack prepends to
a bucket using one read and one update, with no need to retain the old
version of the array. Finally we visit the buckets in index order,
prepending each element to the output. -/

noncomputable section
namespace Universal.RAM
variable {A : Type}

inductive Clear : ℕ → Array (List A) → Prop where
  | zero : Clear 0 #[]
  | push {m : ℕ} {a : Array (List A)} : Clear m a → Clear (m+1) (a.push [])

theorem clear (m : ℕ) : Clear m (Array.replicate m ([] : List A)) := by
  induction m with
  | zero => exact .zero
  | succ m ih => rw [Array.replicate_succ];exact ih.push

inductive Distribute (m : ℕ) : List (ℕ × A) → Array (List A) → ℕ → Prop where
  | init {t : Array (List A)} : Clear m t → Distribute m [] t (m+1)
  | push {i k : ℕ} {v : A} {l : List (ℕ × A)} {t : Array (List A)} :
    Distribute m l t k → (h : i < t.size) →
    Distribute m ((i,v) :: l) (t.set i (v :: t[i])) (k+2)
  | skip {i k : ℕ} {v : A} {l : List (ℕ × A)} {t : Array (List A)} :
    Distribute m l t k → t.size ≤ i → Distribute m ((i,v) :: l) t (k+2)

theorem distribute (m : ℕ) (l : List (ℕ × A)) :
    Distribute m l (bins m l) (m+1+2*l.length) := by
  induction l with
  | nil =>
    simp only [List.length_nil,mul_zero,Nat.add_zero,bins]
    exact .init (clear m)
  | cons a l ih =>
    rcases a with ⟨i,v⟩
    rw [List.length_cons,mul_add,mul_one,← add_assoc,bins]
    dsimp only
    split
    · exact ih.push (by assumption)
    · exact ih.skip (by omega)

theorem push_len (t : List (List A)) (i : ℕ) (h : i < t.length) (v : A) :
    (t.set i (v :: t[i])).flatten.length = t.flatten.length + 1 := by
  induction t generalizing i with
  | nil => simp at h
  | cons x t ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.set_cons_succ,List.getElem_cons_succ,List.flatten_cons,
        List.length_append,ih,add_assoc]

theorem bins_len (m : ℕ) (l : List (ℕ × A)) :
    (bins m l).size = m ∧ (bins m l).toList.flatten.length ≤ l.length := by
  induction l with
  | nil => simp [bins]
  | cons a l ih =>
    rcases a with ⟨i,v⟩
    rw [bins,List.length_cons]
    dsimp only
    split
    · rename_i h
      have e := push_len (bins m l).toList i (by simpa using h) v
      rw [Array.getElem_toList] at e
      rw [Array.size_set,Array.toList_set,e]
      exact ⟨ih.1,Nat.succ_le_succ ih.2⟩
    · exact ⟨ih.1,ih.2.trans (Nat.le_succ _)⟩

inductive Gather : List (List A) → List A → List A → ℕ → Prop where
  | stop {r : List A} : Gather [] r r 1
  | more {s r v y : List A} {t : List (List A)} {i j : ℕ} :
    Reverse s r v i → Gather t v y j → Gather (s :: t) r y (i+j+1)

theorem gather (t : List (List A)) (r : List A) :
    Gather t r (t.flatten.reverse ++ r) (t.flatten.length + 2*t.length + 1) := by
  induction t generalizing r with
  | nil => simp;exact .stop
  | cons s t ih =>
    rw [List.flatten_cons,List.reverse_append,List.append_assoc,List.length_append,List.length_cons]
    convert Gather.more (reverse s r) (ih (s.reverse ++ r)) using 1
    omega

inductive Counting (m : ℕ) (s : List (ℕ × A)) (y : List A) : ℕ → Prop where
  | sort {t : Array (List A)} {i j : ℕ} :
    Distribute m s t i → Gather t.toList [] y j → Counting m s y (i+t.size+j+1)

theorem counting (m : ℕ) (s : List (ℕ × A)) :
    ∃ k, Counting m s (scatter m s) k ∧ k ≤ 5*(m+s.length)+3 := by
  have h := gather (bins m s).toList []
  rw [List.append_nil,Array.length_toList] at h
  refine ⟨_,.sort (distribute m s) h,?_⟩
  change m+1+2*s.length+(bins m s).size+((bins m s).toList.flatten.length+2*(bins m s).size+1)+1 ≤ _
  obtain ⟨a,b⟩ := bins_len m s
  omega

end Universal.RAM
