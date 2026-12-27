import Universal.Profiles

/-! # Realigning the blocks of a failed packing

Give each block its full height profile, measured from the previous
shelf bottom. A piece then contributes its area exactly once, including
any unused height. -/

noncomputable section
namespace Universal

variable {P l N a r : Tiles} {Z z w B u g c : ℝ} {n : Tile}

theorem aligned_full (h : ∀ p ∈ l, n.h ≤ p.h) {y : ℝ} (lo : Z-z ≤ y)
    (hi : y < Z-(z-n.h)) : aligned (l ++ [n]) (Z-z) y = width l + n.w := by
  rw [aligned,ite_eq_left lo,block_full]
  · simp
  · have t : y-(Z-z) < n.h := by linarith
    simp only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    exact ⟨fun p hp => t.trans_le (h _ hp),t⟩

theorem Crash.cover (fail : Crash P B u z w l) (hw : w ≤ u) (Z : ℝ) :
    ∃ U : ℝ → ℝ, Charge U (area l) ∧ (∀ y, 0 ≤ U y) ∧
    ∀ y, Z-z ≤ y → y < Z-u → B-u ≤ block P (Z-y)+U y := by
  induction fail with
  | @stop z w l bad =>
    refine ⟨aligned l (Z-z),aligned_cost _ _,aligned_nn _ _,?_⟩
    intro y hy h
    have hb := block_anti P (by linarith only [hy] : Z-y ≤ z)
    rcases bad with bad|bad
    · linarith only [bad,h,hy]
    linarith only [bad,hb,hw,aligned_nn l (Z-z) y]
  | @step z w a n r floor room force tall short sm next ih =>
    obtain ⟨V,hv,hn,hc⟩ := ih sm
    refine ⟨fun y => aligned (a ++ [n]) (Z-z) y + V y,?_,
      fun y => add_nonneg (aligned_nn _ _ _) (hn y),?_⟩
    · simpa only [area_append,area_cons,area_nil,add_zero,add_assoc] using
        (aligned_cost (a ++ [n]) (Z-z)).add hv
    · intro y hy h
      rcases lt_or_ge y (Z-(z-n.h)) with h'|h'
      · dsimp only
        rw [aligned_full tall hy h']
        linarith only [force,hw,hn y,block_anti P (by linarith only [hy] : Z-y ≤ z)]
      linarith only [hc y h' h,aligned_nn (a ++ [n]) (Z-z) y]

/-- Any large piece after the first block would by itself exhaust
the residual area. This includes failure of the second leader. -/
theorem first_block (hg : 0 < g) (g₁ : c < g^2) (g₂ : c < g*(2*g-(Z-u)))
    (hu : u < Z) (hw : w ≤ u) (force : B < block P Z + w + width a + n.w)
    (tall : ∀ t ∈ a, n.h ≤ t.h) (short : ∀ t ∈ r, t.h ≤ n.h) (sm : n.w ≤ u)
    (flat : ∀ p ∈ r, p.h ≤ p.w) (next : Crash P B u (Z-n.h) n.w r)
    (cap : slack P B u Z (a ++ n :: r) ≤ c) (hc : 0 ≤ c) :
    ∀ p ∈ r, p.h ≤ g := by
  have h₁ := gain_step r hu force
  have h₂ := mul_nonneg (sub_nonneg.mpr hw) (stepLen_nn n hu.le)
  have h₃ : 0 ≤ unused a n (stepLen u Z n) := unused_nn tall (min_le_left _ _)
  intro p hp
  by_contra! h
  have low := next.leftover sm hp
  have hh := short p hp
  have h₄ : c < g * (p.h - max (Z-n.h-u) 0) := by
    rcases le_total (Z-n.h-u) 0 with h'|h'
    · rw [max_eq_right h']
      linarith only [g₁,mul_lt_mul_of_pos_left h hg]
    · rw [max_eq_left h']
      linarith only [g₂,mul_lt_mul_of_pos_left h hg,
        mul_le_mul_of_nonneg_left hh hg.le]
  have pos := pos_of_mul_pos_right (hc.trans_lt h₄) hg.le
  have h₅ := mul_le_mul_of_nonneg_right (h.le.trans (flat p hp)) pos.le
  linarith only [low,h₁,h₂,h₃,h₄,h₅,cap]

/-- After the first shelf fits, the profile of the upper pieces can
be used everywhere, and the extra first-shelf width can be used up
to depth g. -/
theorem realign (fail : Crash P W u Z w l)
    (hu : u < Z) (hw : w ≤ u) (room : block P Z + w ≤ W)
    (flat : ∀ p ∈ l, p.h ≤ p.w)
    (hg : 0 < g) (g₁ : c < g^2) (g₂ : c < g*(2*g-(Z-u)))
    (cap : slack P W u Z l ≤ c) (hc : 0 ≤ c)
    (profile : ∀ y, over N y ≤ block l (max y g))
    (reserve : ∀ y, y < g → u-w ≤ over N y) :
    ∃ U : ℝ → ℝ, Charge U (area l) ∧ (∀ y, 0 ≤ U y) ∧
      (∀ y, 0 < y → over N y ≤ U y) ∧
      ∀ y, 0 < y → y < Z-u →
        W-u + (if y < g then u-w else 0) ≤ block P (Z-y)+U y := by
  cases fail with
  | stop bad => rcases bad with h|h <;> linarith
  | @step _ _ a n r _ _ force tall short sm next =>
    have hr := first_block hg g₁ g₂ hu hw force tall short sm
      (fun p hp => flat p (List.mem_append_right _ (.tail _ hp))) next cap hc
    have comparison : ∀ y, 0 < y → over N y ≤ aligned (a ++ [n]) 0 y := by
      intro y hy
      rw [aligned,ite_eq_left hy.le,sub_zero]
      have h := profile y
      rw [← List.singleton_append (x := n), ← List.append_assoc,block_append,
        block_zero (l := r) (fun p hp => (hr p hp).trans (le_max_right y g)),add_zero] at h
      exact h.trans (block_anti _ (le_max_left _ _))
    obtain ⟨V,hv,hn,hc'⟩ := next.cover sm Z
    refine ⟨fun y => aligned (a ++ [n]) 0 y + V y,?_,
      fun y => add_nonneg (aligned_nn _ _ _) (hn y),
      fun y hy => (comparison y hy).trans (le_add_of_nonneg_right (hn y)),?_⟩
    · simpa only [area_append,area_cons,area_nil,add_zero,add_assoc] using
        (aligned_cost (a ++ [n]) 0).add hv
    intro y hy h
    rcases lt_or_ge y (Z-(Z-n.h)) with low|low
    · have t := aligned_full tall (by linarith only [hy] : Z-Z ≤ y) low
      rw [sub_self] at t
      dsimp only
      rw [t]
      have h₁ := block_anti P (by linarith only [hy] : Z-y ≤ Z)
      split <;> linarith only [force,h₁,hw,hn y]
    · have h₁ := hc' y low h
      split
      · next h₂ => linarith only [h₁,reserve y h₂,comparison y hy]
      · linarith only [h₁,aligned_nn (a ++ [n]) 0 y]

end Universal
