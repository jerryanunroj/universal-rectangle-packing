import Universal.Article
import Universal.RAM.Main

/-! # What the program returns

Read the program's output as an indexed family of actual subsets of
the plane. The boxes in the output list are precisely images of the
input rectangles. Reindexing in this proof is by the labels already
present in the output, even when many pieces are congruent. -/

noncomputable section
open Set Real
namespace Universal.Article
open Alg RAM
variable {n : ℕ} {w h : Fin n → ℝ} {l : Plot}

def Realizes (w h : Fin n → ℝ) (l : Plot) : Prop :=
  ∃ (z : Fin n → Place) (x y θ : Fin n → ℝ), (List.ofFn z).Perm l ∧
    (∀ i, (z i).label = i.val ∧ θ i ∈ ({0,π/2} : Set ℝ) ∧
      placed (w i) (h i) (x i) (y i) (θ i) =
        Icc (z i).x ((z i).x+(z i).w) ×ˢ Icc (z i).y ((z i).y+(z i).h) ∧
      placed (w i) (h i) (x i) (y i) (θ i) ⊆ Icc 0 (sqrt 2) ×ˢ Icc 0 (2/sqrt 3)) ∧
    Pairwise (fun i j =>
      Disjoint (interior (placed (w i) (h i) (x i) (y i) (θ i)))
               (interior (placed (w j) (h j) (x j) (y j) (θ j))))

theorem decode (a : Correct w h l) : Realizes w h l := by
  classical
  have label (i : Fin n) : ∃ p ∈ l, p.label = i.val :=
    List.mem_map.mp (a.1.mem_iff.mpr (List.mem_range.mpr i.isLt))
  choose z hz e using label
  have ok (i : Fin n) : Oriented (w i) (h i) (z i).coord ∧ Inside W H (z i).coord := by
    obtain ⟨j,he,b,c⟩ := a.2.1 _ (hz i)
    obtain rfl : i = j := Fin.ext ((e i).symm.trans he)
    exact ⟨b,c⟩
  have inj : Function.Injective z := fun i j h =>
    Fin.ext ((e i).symm.trans (h.symm ▸ e j : (z i).label = j.val))
  have nodup := a.1.symm.nodup List.nodup_range
  have perm : (List.ofFn z).Perm l := by
    apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_ofFn_ofInjective inj)
      (List.Nodup.of_map _ nodup)
    ext q
    simp only [List.mem_toFinset,List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      exact hz i
    · intro h
      obtain ⟨i,f,_⟩ := a.2.1 q h
      exact ⟨i,List.inj_on_of_nodup_map nodup (hz i) h ((e i).trans f.symm)⟩
  choose x y θ g r using fun i => axis (ok i).1
  refine ⟨z,x,y,θ,perm,fun i => ⟨e i,g i,r i,?_⟩,?_⟩
  · rw [r]
    exact axis_inside (ok i).2
  · intro i j h
    rw [r,r]
    exact axis_apart (a.2.2 _ (hz i) _ (hz j) (by rw [e,e];exact Fin.val_ne_of_ne h))

theorem construction :
    ∃ p : Code Tiles Plot, ∃ K : ℕ, ∀ (m : Model) (n : ℕ) (w h : Fin n → ℝ)
      (sizes : ∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1),
      ∑ i, w i*h i ≤ 1 →
      let input := List.ofFn (fun i : Fin n =>
        Tile.mk (w i) (h i) (sizes i).1 (sizes i).2.2.1 i.val)
      ∃ y time space, Executes (cfg m n) p input y time space ∧ Realizes w h y ∧
        time ≤ K*(n+1)*(match m with
          | .arithmetic => 1+Nat.log 2 (Nat.log 2 n+1)
          | .floor => 1) ∧ space ≤ K*(n+1) := by
  obtain ⟨p,K,r⟩ := program
  refine ⟨p,K,?_⟩
  intro m n w h sizes budget
  obtain ⟨t,s,e,k,b,u⟩ := r m n w h ⟨sizes,budget⟩
  exact ⟨_,t,s,e,decode k,by cases m <;> exact b,u⟩

end Universal.Article
