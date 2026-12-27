import Universal.RAM.Machine

/-! # Determinacy and the interface to bucket sort -/

noncomputable section
namespace Universal.RAM
open Alg
variable {A B : Type}

theorem bins_fill {m : ℕ} (k : A → Fin m) (f : A → B) (s : List A) :
    bins m (s.map fun a => ((k a).val,f a)) =
      (fill k s).data.map (List.map f) := by
  induction s with
  | nil => simp [bins,fill,Buckets.empty]
  | cons a s ih =>
    have h := (k a).isLt
    have eq := (fill k s).size
    simp only [List.map_cons,bins,ih,Array.size_map,fill,Buckets.put]
    rw [dite_eq_left (by omega),Array.map_set,Array.getElem_map,List.map_cons]

theorem scatter_sort {m : ℕ} (k : A → Fin m) (f : A → B) (s : List A) :
    scatter m (s.map fun a => ((k a).val,f a)) =
      (bucketSort k s).data.map f := by
  simp only [scatter,bins_fill,Array.toList_map,bucketSort,List.map_reverse,List.map_flatten]

theorem same_grid {m : Model} {n : ℕ} (t : Grid m n) :
    t = grid m n t.npos := by
  have eq : t.vals = (grid m n t.npos).vals := by
    apply Array.ext
    · rw [t.size,(grid m n t.npos).size]
    · intro i hi hi'
      rw [t.spec,(grid m n t.npos).spec]
  suffices ∀ a b : Grid m n, a.vals = b.vals → a = b from this _ _ eq
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e
  cases e; rfl

end Universal.RAM
