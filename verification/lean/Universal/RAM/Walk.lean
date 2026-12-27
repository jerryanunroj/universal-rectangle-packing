import Universal.RAM.Semantics

/-! # Expanding the list primitives

Each constructor records a fixed-size step, with a return step
when an unfinished list has to be rebuilt. A list cell holds a
value (or pointer), the next pointer and the cached length. -/

noncomputable section
namespace Universal.RAM
variable {A : Type}

inductive AppendTo (t : List A) : List A → List A → ℕ → Prop where
  | stop : AppendTo t [] t 1
  | next {a : A} {s r : List A} {k : ℕ} :
    AppendTo t s r k → AppendTo t (a :: s) (a :: r) (k+2)

theorem append_to (s t : List A) : AppendTo t s (s++t) (2*s.length+1) := by
  induction s with
  | nil => exact .stop
  | cons a s ih =>
    rw [List.length_cons,mul_add,mul_one,add_right_comm]
    exact ih.next

inductive Reverse : List A → List A → List A → ℕ → Prop where
  | stop {r : List A} : Reverse [] r r 1
  | next {a : A} {s r t : List A} {k : ℕ} :
    Reverse s (a :: r) t k → Reverse (a :: s) r t (k+1)

theorem reverse (s r : List A) : Reverse s r (s.reverse ++ r) (s.length+1) := by
  induction s generalizing r with
  | nil => exact .stop
  | cons a s ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact (ih _).next

inductive SplitAt : ℕ → List A → List A → List A → ℕ → Prop where
  | done {s : List A} : SplitAt 0 s [] s 1
  | nil {i : ℕ} : SplitAt (i+1) ([] : List A) [] [] 1
  | next {a : A} {s r t : List A} {k i : ℕ} :
    SplitAt i s r t k → SplitAt (i+1) (a :: s) (a :: r) t (k+2)

theorem split_at (i : ℕ) (s : List A) :
    ∃ k, SplitAt i s (s.take i) (s.drop i) k ∧ k ≤ 2*s.length+1 := by
  induction s generalizing i with
  | nil =>
    cases i
    · exact ⟨_,.done,by simp⟩
    · exact ⟨_,.nil,by simp⟩
  | cons a s ih =>
    cases i with
    | zero => exact ⟨_,.done,by omega⟩
    | succ i =>
      obtain ⟨k,t,h⟩ := ih i
      exact ⟨_,t.next,by rw [List.length_cons];omega⟩

end Universal.RAM
