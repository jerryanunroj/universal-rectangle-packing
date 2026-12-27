import Universal.Rank
import Universal.Pieces

/-! # Median partition with multiplicities

The two strict sublists both have at most half the input length.
A single linear scan of the equal list replaces tie-breaking by index. -/

noncomputable section
namespace Universal.Alg

structure Parts (l : Tiles) (f : Tile → Prop) where
  yes : Tiles
  no : Tiles
  perm : (yes ++ no).Perm l
  good : ∀ p ∈ yes, f p
  bad : ∀ p ∈ no, ¬ f p

def parts (l : Tiles) (f : Tile → Prop) [DecidablePred f] : Parts l f :=
  ⟨_,_, List.filter_append_perm (fun p => decide (f p)) l,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,
    fun _ h => by simpa using (List.mem_filter.mp h).2⟩

variable {l a b : Tiles} {k : Tile → ℝ} {x : ℝ}

theorem Parts.yes_mem {f : Tile → Prop} (p : Parts l f) :
    ∀ t ∈ p.yes, t ∈ l := fun _ h => p.perm.mem_iff.mp (List.mem_append_left _ h)
theorem Parts.no_mem {f : Tile → Prop} (p : Parts l f) :
    ∀ t ∈ p.no, t ∈ l := fun _ h => p.perm.mem_iff.mp (List.mem_append_right _ h)

structure Halves (k : Tile → ℝ) (l : Tiles) where
  x : ℝ
  a : Tiles
  e : Tiles
  b : Tiles
  perm : (a ++ e ++ b).Perm l
  lo : ∀ t ∈ a, k t < x
  eq : ∀ t ∈ e, k t = x
  hi : ∀ t ∈ b, x < k t
  mem : ∃ t ∈ l, k t = x
  left : 2*a.length ≤ l.length
  right : 2*b.length ≤ l.length
  work : ℕ
  time : work ≤ 1100*l.length

theorem Halves.all {P : Tile → Prop} (s : Halves k l) (h : ∀ t ∈ l, P t) :
    (∀ t ∈ s.a, P t) ∧ (∀ t ∈ s.e, P t) ∧ (∀ t ∈ s.b, P t) := by
  have h' : ∀ t ∈ s.a ++ s.e ++ s.b, P t := fun t ht => h t (s.perm.mem_iff.mp ht)
  simp only [List.forall_mem_append,and_assoc] at h'
  exact h'

theorem filter_length (h : (a ++ b).Perm l)
    (p : Tile → Bool) (yes : ∀ t ∈ a, p t = true) (no : ∀ t ∈ b, p t = false) :
    (l.filter p).length = a.length := by
  rw [← (h.filter p).length_eq,List.filter_append,List.filter_eq_self.mpr yes,
    List.filter_eq_nil_iff.mpr (by simpa using no),List.append_nil]

def halves (k : Tile → ℝ) (l : Tiles) (h : 0 < l.length) : Halves k l := by
  let v := l.map k
  have hl : v.length = l.length := List.length_map k
  let m := rank v (v.length/2) (by omega)
  let u := parts l fun t => k t < m.val
  let w := parts u.no fun t => ¬m.val < k t
  have perm := (w.perm.append_left u.yes).trans u.perm
  have he : ∀ t ∈ w.yes, k t = m.val :=
    fun t ht => le_antisymm (le_of_not_gt (w.good _ ht))
      (le_of_not_gt (u.bad _ (w.yes_mem _ ht)))
  have hb : ∀ t ∈ w.no, m.val < k t := fun t ht => not_not.mp (w.bad _ ht)
  refine ⟨m.val,u.yes,w.yes,w.no,by rwa [List.append_assoc],u.good,he,hb,
    List.mem_map.mp m.mem,?_,?_,m.work+80*l.length,?_⟩
  · have h₁ := m.lt
    unfold v at h₁
    rw [less,List.filter_map,List.length_map,Function.comp_def,
      filter_length u.perm (fun t => decide (k t < m.val)) (fun t ht => decide_eq_true (u.good t ht))
        (fun t ht => decide_eq_false (u.bad t ht))] at h₁
    have hl' : (l.map k).length = l.length := hl
    omega
  · have h₂ := m.gt
    have p : (w.no ++ (u.yes ++ w.yes)).Perm l := List.perm_append_comm.trans (by
      rwa [List.append_assoc])
    have hnot : ∀ t ∈ u.yes ++ w.yes, ¬m.val < k t := List.forall_mem_append.mpr
      ⟨fun t ht => not_lt.mpr (u.good t ht).le,fun t ht => not_lt.mpr (he t ht).le⟩
    unfold v at h₂
    rw [more,List.filter_map,List.length_map,Function.comp_def,
      filter_length p (fun t => decide (m.val < k t)) (fun t ht => decide_eq_true (hb t ht))
        (fun t ht => decide_eq_false (hnot t ht))] at h₂
    have hl' : (l.map k).length = l.length := hl
    omega
  · have := m.bound; omega

end Universal.Alg
