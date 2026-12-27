import Universal.Short

/-! # Why the flat piece must start the second shelf

The length charged to a third leader can be used directly. Its unused
area dominates δ(δ-b), even when that expression is negative. -/

noncomputable section
namespace Universal

variable {P l a r : Tiles} {n p : Tile} {B u z w : ℝ}

theorem big_area (h : δ < p.w ∧ δ < p.h) : e < p.area := by
  rw [← dsq, sq,Tile.area]
  exact mul_lt_mul h.1 h.2.le dpos p.wn |>.trans_le le_rfl

theorem stop_pay (bad : z < u ∨ B < block P z + w) (hw : w ≤ u) (l : Tiles) :
    area l ≤ slack P B u z l := by
  rcases le_or_gt z u with h|h
  · exact (slack_low _ _ _ h).ge
  linarith only [blocked_gain l h bad, mul_nonneg (sub_nonneg.mpr hw) (sub_pos.mpr h).le]

theorem third_price {x v : ℝ} (hu : α < u) (hv : 0 ≤ v) (hx : x ≤ Y u - v) :
    pool u ≤ (u-x)*v + δ*(δ-v) := by
  have t : δ + Y u - u ≤ H - 2*u := by
    unfold Y
    have g := a_gap
    unfold Δ at g
    linarith only [hu,g]
  rw [pool_eq]
  linarith only [dsq,mul_le_mul_of_nonneg_right hx hv,mul_le_mul_of_nonneg_right t hv,
    sq_nonneg (v-(H-2*u)/2),sq_nonneg (H-2*u)]

theorem no_third (hu : α < u) (hw : w ≤ u)
    (small : ∀ t ∈ l, δ < t.w ∧ δ < t.h)
    (ht : w ≤ W-u-z)
    (fail : Crash P H u z w l) (price : slack P H u z l < pool u) : l = [] := by
  by_contra hne
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil l hne
  have he := (big_area (small p hp)).trans_le (le_area hp)
  have hz : u < z := by
    by_contra! h
    rw [slack_low _ _ _ h] at price
    linarith only [price,he,pool_le u]
  cases fail with
  | stop bad => exact (not_lt.mpr (stop_pay bad hw _)) (price.trans_le (pool_le _ ) |>.trans he)
  | @step _ _ a m r floor room force tall short sm next =>
    have hm := small m (List.mem_append_right _ (by simp))
    let b := stepLen u z m
    have hb : b ≤ m.h := min_le_left _ _
    have hz' : b ≤ z-u := min_le_right _ _
    have hg := third_price (x := w) hu (stepLen_nn m floor)
      (by unfold Y; linarith only [hz',ht])
    have hl := unused_member (p := m) tall hb (List.mem_append_right _ (by simp))
    have hr : δ*(δ-b) ≤ unused a m b := by
      linarith only [hl,mul_le_mul_of_nonneg_left hm.2.le dpos.le,
        mul_le_mul_of_nonneg_right hm.1.le (sub_nonneg.mpr hb)]
    change pool u ≤ (u-w)*b + δ*(δ-b) at hg
    have h := gain_step r hz force
    linarith only [price,hg,hr,h,next.nonneg sm]

theorem Crash.empty (c : Crash P B u z w []) : z < u ∨ B < block P z + w := by
  generalize e : ([] : Tiles) = l at c
  cases c with
  | stop bad => exact bad
  | step => simp at e

theorem last_piece (hu : α < u) (hhigh : u < W/2) (hw : w ≤ u)
    (large : ∀ t ∈ a ++ [p], δ < t.w ∧ δ < t.h)
    (stand : ∀ t ∈ a, t.w ≤ t.h)
    (crash : Crash P H u (W-u) w (a ++ [p]))
    (pay : slack P H u (W-u) (a ++ [p]) < pool u) :
    block P (W-u) + w + width a ≤ H ∧
      H < block P (W-u) + w + width a + p.w ∧ Crash P H u (W-u-p.h) p.w [] := by
  have hz : u < W-u := by linarith
  generalize heq : a ++ [p] = l at crash pay large
  cases crash with
  | stop bad =>
    have hp : p ∈ l := by rw [← heq]; simp
    have he := (big_area (large p hp)).trans_le (le_area hp)
    linarith only [he,stop_pay bad hw l,pay,pool_le u]
  | @step _ _ k n r floor room force tall short sm next =>
    have hb : 0 ≤ unused k n (stepLen u (W-u) n) := unused_nn tall (min_le_left _ _)
    have t : slack P H u (W-u-n.h) r < pool u := by
      linarith only [pay,gain_step r hz force,hb,
        mul_nonneg (sub_nonneg.mpr hw) (stepLen_nn n floor)]
    have rnil : r = [] := by
      by_contra h
      obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil h
      have hn : n ∈ a := by
        have e := congrArg List.dropLast heq
        rw [List.dropLast_concat,List.dropLast_append_cons,List.dropLast_cons_of_ne_nil
          (by simp : x :: l ≠ [])] at e
        rw [e]
        simp
      have g := no_third hu sm
        (fun t ht => large t (List.mem_append_right _ (.tail n ht)))
        (by linarith only [stand n hn]) next t
      simp at g
    subst r
    obtain ⟨ha,hp⟩ := List.append_inj' heq rfl
    simp at hp
    subst p
    rw [ha]
    exact ⟨room,force,next⟩

end Universal
