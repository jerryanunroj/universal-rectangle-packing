import Universal.Asymptotics
import Universal.Axis

/-! # A second route to the upper bound

Use the finite real-arithmetic program on arbitrary initial segments,
then pass to one subsequence converging at every label. This follows
the sequential argument in Section 2. The main proof instead uses the
finite intersection property and the elementary packing construction.
Neither needs a longest piece in the infinite family. -/

noncomputable section
open Filter Set Real Topology
namespace Universal.Article
open Alg RAM
variable {I : Type} {w h : I → ℝ}

theorem Realizes.fits {n : ℕ} {f g : Fin n → ℝ} {y : Plot} (r : Realizes f g y) :
    Fits {0,π/2} W H f g := by
  obtain ⟨_,x,y,t,_,u,p⟩ := r
  exact ⟨x,y,t,fun i => (u i).2.1,fun i => (u i).2.2.2,p⟩

theorem program_segment (a : Admissible w h) (s : Finset I) :
    (configs w h s).Nonempty := by
  classical
  let e := s.equivFin
  let f (i : Fin s.card) := w (e.symm i)
  let g (i : Fin s.card) := h (e.symm i)
  have sizes : ∀ i, 0 < f i ∧ f i ≤ 1 ∧ 0 < g i ∧ g i ≤ 1 :=
    fun _ => a.sides _
  have area : ∑ i, f i*g i ≤ 1 := by
    rw [show (∑ i, f i*g i) = ∑ i : s, w i*h i from
      e.symm.sum_comp (fun i => w i*h i),Finset.sum_coe_sort s (fun i => w i*h i)]
    exact a.sum_le s
  obtain ⟨_,_,_,_,_,ok,_⟩ := proposition_two
  obtain ⟨_,_,_,_,realized,_,_⟩ := ok s.card f g sizes area
  obtain ⟨q,u,v⟩ := (right_angles_iff (fun i => ⟨(sizes i).1,(sizes i).2.2.1⟩)).mp realized.fits
  let z (i : I) := if hi : i ∈ s then q (e ⟨i,hi⟩) else ((0,0),(0,0))
  have localFit (i : I) (hi : i ∈ s) : Oriented (w i) (h i) (z i) ∧ Inside W H (z i) := by
    simpa only [z,dite_eq_left hi,f,g,Equiv.symm_apply_apply] using u (e ⟨i,hi⟩)
  refine ⟨z,?_,localFit,?_⟩
  · intro i _
    by_cases hi : i ∈ s
    · exact coord_mem a i (localFit i hi)
    simpa [z,hi] using zero_mem
  · intro i hi j hj hne
    simp only [z,dite_eq_left hi,dite_eq_left hj]
    exact v _ _ (fun eq => hne (congrArg Subtype.val (e.injective eq)))

/-- No compatibility hypothesis is imposed on the successive finite
packings. Outside the segment the coordinates may be arbitrary values
in the same compact set. -/
theorem diagonal [Countable I] (s : ℕ → Finset I)
    (cover : ∀ i, ∀ᶠ n in atTop, i ∈ s n)
    (x : ℕ → I → Coord) (hx : ∀ n, x n ∈ configs w h (s n)) :
    ∃ (z : I → Coord) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i, Tendsto (fun n => x (φ n) i) atTop (𝓝 (z i))) ∧
      (∀ i, Oriented (w i) (h i) (z i) ∧ Inside W H (z i)) ∧
      ∀ i j, i ≠ j → Separate (z i) (z j) := by
  classical
  have compact := isCompact_univ_pi fun _ : I => space_compact
  obtain ⟨z,_,φ,mono,lim⟩ := compact.tendsto_subseq (x := x) fun n => (hx n).1
  have all (t : Finset I) : z ∈ configs w h t := by
    have hit : ∀ᶠ n in atTop, t ⊆ s (φ n) :=
      (t.eventually_all (p := fun i n => i ∈ s (φ n))).mpr
        fun i _ => mono.tendsto_atTop.eventually (cover i)
    apply (configs_compact w h t).isClosed.mem_of_tendsto lim
    exact hit.mono fun n hn => configs_anti w h hn (hx (φ n))
  exact ⟨z,φ,mono,tendsto_pi_nhds.mp lim,fun i => (all {i}).2.1 i (by simp),
    fun i j => (all {i,j}).2.2 i (by simp) j (by simp)⟩

/-- This derivation uses the costed program and sequential compactness
without invoking the finite packing theorem or either main theorem. -/
theorem by_program : UniversalBox {0,π/2} (sqrt 2) (2/sqrt 3) := by
  intro I inst w h sizes summable total
  have a : Admissible w h := ⟨sizes,_,total,summable.hasSum⟩
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  let s (n : ℕ) := (Finset.range n).preimage e he.injOn
  have cover (i : I) : ∀ᶠ n in atTop, i ∈ s n := by
    filter_upwards [eventually_gt_atTop (e i)] with n h
    exact Finset.mem_preimage.mpr (Finset.mem_range.mpr h)
  choose x hx using fun n => program_segment a (s n)
  obtain ⟨z,_,_,_,u,v⟩ := diagonal s cover x hx
  exact right_angles ⟨z,u,v⟩

end Universal.Article
