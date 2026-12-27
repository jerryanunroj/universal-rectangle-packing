import Universal.Indexed
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Compactness after packing

All constraints on finitely many labels are closed in a common compact
product. A finite union of sets of labels suffices to impose any finite
collection of constraints. -/

noncomputable section
open Set
namespace Universal

universe v
variable {ι : Type v} {w h : ι → ℝ} {D d : ℝ}

def Coord.space : Set Coord :=
  (Icc 0 W ×ˢ Icc 0 H) ×ˢ (Icc 0 1 ×ˢ Icc 0 1)

theorem space_compact : IsCompact Coord.space :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

theorem zero_mem : ((0,0),(0,0)) ∈ Coord.space :=
  ⟨⟨⟨le_rfl,Wpos.le⟩,⟨le_rfl,Hpos.le⟩⟩,⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩⟩

theorem oriented_side (a : Admissible w h) (i : ι) {z : Coord}
    (hz : Oriented (w i) (h i) z) :
    0 < z.2.1 ∧ z.2.1 ≤ 1 ∧ 0 < z.2.2 ∧ z.2.2 ≤ 1 := by
  rcases hz with e|e
  · rw [e]; exact a.sides i
  · rw [e]
    obtain ⟨t₁,t₂,t₃,t₄⟩ := a.sides i
    exact ⟨t₃,t₄,t₁,t₂⟩

theorem coord_mem (a : Admissible w h) (i : ι) {z : Coord}
    (hz : Oriented (w i) (h i) z ∧ Inside W H z) : z ∈ Coord.space := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := oriented_side a i hz.1
  obtain ⟨l,b,r,t⟩ := hz.2
  exact ⟨⟨⟨l, by linarith only [r,h₁]⟩,⟨b, by linarith only [t,h₃]⟩⟩,
    ⟨⟨h₁.le,h₂⟩,⟨h₃.le,h₄⟩⟩⟩

def Conditions (w h : ι → ℝ) (s : Finset ι) (z : ι → Coord) :=
  (∀ i ∈ s, Oriented (w i) (h i) (z i) ∧ Inside W H (z i)) ∧
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Separate (z i) (z j)

private theorem closed_all {J : Sort*} {X : Type*} [TopologicalSpace X] {P : J → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  rw [show {x | ∀ i, P i x} = ⋂ i, {x | P i x} by ext; simp]
  exact isClosed_iInter h

theorem constraints_closed (w h : ι → ℝ) (s : Finset ι) :
    IsClosed {z | Conditions w h s z} := by
  unfold Conditions Inside Oriented Separate
  apply IsClosed.and
  · refine closed_all fun i => closed_all fun _ => ?_
    have c : Continuous (fun z : ι → Coord => (z i).2) := by fun_prop
    exact ((isClosed_eq c continuous_const).union (isClosed_eq c continuous_const)).and
      ((isClosed_le continuous_const (by fun_prop)).and
      ((isClosed_le continuous_const (by fun_prop)).and
      ((isClosed_le (by fun_prop) continuous_const).and
       (isClosed_le (by fun_prop) continuous_const))))
  · refine closed_all fun i => closed_all fun _ => closed_all fun j =>
      closed_all fun _ => closed_all fun _ => ?_
    have left (a b : ι) :
        IsClosed {z : ι → Coord | (z a).1.1 + (z a).2.1 ≤ (z b).1.1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have low (a b : ι) :
        IsClosed {z : ι → Coord | (z a).1.2 + (z a).2.2 ≤ (z b).1.2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact (left i j).union ((left j i).union ((low i j).union (low j i)))

def configs (w h : ι → ℝ) (s : Finset ι) :=
  (univ.pi (fun _ : ι => Coord.space)) ∩ {z | Conditions w h s z}

theorem configs_compact (w h : ι → ℝ) (s : Finset ι) : IsCompact (configs w h s) :=
  (isCompact_univ_pi fun _ => space_compact).inter_right (constraints_closed w h s)

theorem configs_anti (w h : ι → ℝ) {s t : Finset ι} (h₁ : s ⊆ t) :
    configs w h t ⊆ configs w h s :=
  fun _ hz => ⟨hz.1, fun i hi => hz.2.1 i (h₁ hi),
    fun i hi j hj => hz.2.2 i (h₁ hi) j (h₁ hj)⟩

theorem configs_nonempty (a : Admissible w h) (s : Finset ι) : (configs w h s).Nonempty := by
  classical
  obtain ⟨z,hi,hj⟩ := finite_coords a s
  let y (i : ι) := if i ∈ s then z i else ((0,0),(0,0))
  refine ⟨y,?_,?_,?_⟩
  · intro i _
    by_cases hx : i ∈ s
    · simpa only [y,ite_eq_left hx] using coord_mem a i (hi i hx)
    simpa only [y,ite_eq_right hx] using zero_mem
  · exact fun i hx => by simpa only [y,ite_eq_left hx] using hi i hx
  · exact fun i hx j ht => by simpa only [y,ite_eq_left hx,ite_eq_left ht] using hj i hx j ht

/-- No assumption about the ordering or even the cardinality of the
index type is necessary once all finite subsums obey the area bound. -/
theorem orthogonal_packing (a : Admissible w h) : Orthogonal W H w h := by
  classical
  have dir : Directed (· ⊇ ·) (configs w h) :=
    fun s t => ⟨s ∪ t,configs_anti w h Finset.subset_union_left,
      configs_anti w h Finset.subset_union_right⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    _ dir (configs_nonempty a) (configs_compact w h) (fun s => (configs_compact w h s).isClosed)
  have c (s : Finset ι) : Conditions w h s z := (mem_iInter.mp hz s).2
  exact ⟨z,fun i => (c {i}).1 i (by simp),fun i j =>
    (c {i,j}).2 i (by simp) j (by simp)⟩

theorem Orthogonal.mono {X Y : ℝ} (a : Orthogonal D d w h) (h₁ : D ≤ X) (h₂ : d ≤ Y) :
    Orthogonal X Y w h := by
  obtain ⟨z,hi,hs⟩ := a
  refine ⟨z,fun i => ?_,hs⟩
  obtain ⟨ho,l,b,r,t⟩ := hi i
  exact ⟨ho,l,b,r.trans h₁,t.trans h₂⟩

theorem Orthogonal.swap (a : Orthogonal D d w h) : Orthogonal d D w h := by
  obtain ⟨z,hi,hs⟩ := a
  refine ⟨fun i => ((z i).1.swap,(z i).2.swap),fun i => ?_,fun i j h => ?_⟩
  · obtain ⟨ho,l,b,r,t⟩ := hi i
    refine ⟨?_,b,l,t,r⟩
    rcases ho with e|e
    · exact .inr (congrArg Prod.swap e)
    exact .inl (congrArg Prod.swap e)
  · have t := hs i j h
    simp only [Separate] at t ⊢
    tauto

end Universal
