import Universal.Last

/-! # Two shelf tests and two slices through the row -/

noncomputable section
namespace Universal

def depth (u t : ℝ) := max (Y u - t) 0

structure Least (P : Tiles) (S : Tile) (A : Tiles) (t : Tile) (R : Tiles) : Prop
    extends Short P S A (t :: R) where
  least : ∀ p ∈ R, t.w ≤ p.w

structure Tests (P : Tiles) (S : Tile) (A : Tiles) (t : Tile) (R : Tiles) : Prop
    extends Least P S A t R where
  first : H-S.w-width (t :: R) < block P (W-S.h)
  second : W-S.h-t.w < S.h ∨ H < block P (W-S.h-t.w) + t.h

variable {P A R N : Tiles} {S t : Tile}

namespace Least
variable (i : Least P S A t R)
include i

theorem dt : δ < t.w := (i.limits t (by simp)).1
theorem qt : q P < t.w := i.large t (by simp)
theorem tv : t.w ≤ t.h := (i.limits t (by simp)).2.2.1
theorem vu : t.h ≤ S.h := (i.limits t (by simp)).2.2.2
theorem bound (p : Tile) (hp : p ∈ R) : t.w ≤ p.w ∧ p.w ≤ p.h ∧ p.h ≤ S.h :=
  ⟨i.least _ hp,(i.limits _ (.tail _ hp)).2.2⟩
theorem remain : width R*t.w ≤ area R :=
  floor_area fun p hp => (i.least p hp).trans (i.bound p hp).2.1

/-- All pieces stand. -/
theorem first_of_bad (bad : Bad P S (A ++ t :: R)) : H-S.w-width (t :: R) < block P (W-S.h) := by
  have hh : ∀ p ∈ S :: t :: R, p.h ≤ S.h := by
    simp only [List.forall_mem_cons]
    exact ⟨le_rfl,i.vu,fun p hp => (i.bound p hp).2.2⟩
  have h := bad.crowded .short i.pshort.le i.fit (h := S.h) (by linarith only [i.half]) hh
    (by simp [add_left_comm,add_comm])
  rw [width_cons] at h
  linarith only [h]

/-- Turn only the piece of smallest short side. -/
theorem last_leads {a : Tiles} (perm : a.Perm R)
    (failed : Crash P H S.h (W-S.h) S.w (a ++ [t.turn])) :
    block P (W-S.h)+S.w+width a ≤ H ∧ H < block P (W-S.h)+S.w+width a+t.h ∧
      Crash P H S.h (W-S.h-t.w) t.h [] := by
  have g : ∀ p ∈ a, t.w ≤ p.w ∧ p.w ≤ p.h ∧ p.h ≤ S.h :=
    fun p hp => i.bound _ (perm.mem_iff.mp hp)
  have big : ∀ p ∈ a ++ [t.turn], δ < p.w ∧ δ < p.h := by
    have a' := i.dt
    simp only [List.forall_mem_append,List.forall_mem_cons,Tile.turn_h,Tile.turn_w,List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨fun p hp => ⟨a'.trans_le (g p hp).1,a'.trans_le ((g p hp).1.trans (g p hp).2.1)⟩,
      a'.trans_le i.tv,a'⟩
  have pay : slack P H S.h (W-S.h) (a ++ [t.turn]) < pool S.h := by
    rw [slack_high _ _ _ (by linarith only [i.half] : S.h ≤ W-S.h),
      area_append,area_cons,area_nil,Tile.turn_area,area_perm perm]
    have h := i.paid
    rw [area_cons,Y] at h
    linarith only [h,excess_nn P (W-S.h)]
  exact last_piece i.lo i.half i.su big (fun p hp => (g p hp).2.1) failed pay

theorem second_of_crash {a : Tiles} (perm : a.Perm R)
    (failed : Crash P H S.h (W-S.h) S.w (a ++ [t.turn])) :
    W-S.h-t.w < S.h ∨ H < block P (W-S.h-t.w) + t.h :=
  (i.last_leads perm failed).2.2.empty

theorem standing {a : Tiles} (perm : a.Perm R) (ord : Desc Tile.h a) :
    Desc Tile.h (S :: (a ++ [t.turn])) ∧ (∀ p ∈ a ++ [t.turn], p.w ≤ S.h) := by
  have g : ∀ p ∈ a, t.w ≤ p.w ∧ p.w ≤ p.h ∧ p.h ≤ S.h :=
    fun p hp => i.bound _ (perm.mem_iff.mp hp)
  have order : Desc Tile.h (S :: (a ++ [t.turn])) := by
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_append.mpr ⟨ord,by simp,?_⟩⟩
    · simp only [List.forall_mem_append,List.forall_mem_cons,Tile.turn_h,List.not_mem_nil,
        false_implies, implies_true, and_true]
      exact ⟨fun p hp => (g p hp).2.2,i.tv.trans i.vu⟩
    · intro p hp
      simpa using (g p hp).1.trans (g p hp).2.1
  have sm : ∀ p ∈ a ++ [t.turn], p.w ≤ S.h := by
    simp only [List.forall_mem_append,List.forall_mem_cons,Tile.turn_w,List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨fun p hp => (g p hp).2.1.trans (g p hp).2.2,i.vu⟩
  exact ⟨order,sm⟩

theorem failed (bad : Bad P S (A ++ t :: R)) : Tests P S A t R := by
  obtain ⟨a,perm,ord⟩ := sorted Tile.h R
  obtain ⟨order,sm⟩ := i.standing perm ord
  have failed := bad.fail .short i.pshort.le i.fit order sm (by
    simp [bag_perm perm,add_comm,add_left_comm])
  exact ⟨i,i.first_of_bad bad,i.second_of_crash perm failed⟩

end Least

theorem choose_least (i : Short P S A N) (h : N ≠ []) (bad : Bad P S (A ++ N)) :
    ∃ t R, Tests P S A t R ∧ Bad P S (A ++ t :: R) := by
  obtain ⟨a,perm,ord⟩ := sorted (fun p => -p.w) N
  cases a with
  | nil => simp at perm; contradiction
  | cons t r =>
    have no := bad.reorder (perm.append_left A)
    have q : Least P S A t r := ⟨i.reorder_large perm,fun p hp => neg_le_neg_iff.mp
      ((List.pairwise_cons.mp ord).1 p hp)⟩
    exact ⟨t,r,q.failed no,no⟩

namespace Tests
variable (i : Tests P S A t R)
include i

theorem depth_range :
    0 ≤ depth S.h t.w ∧ depth S.h t.w ≤ Y S.h ∧ Y S.h ≤ depth S.h t.w + t.w := by
  unfold depth
  exact ⟨le_max_right _ _,max_le (by linarith only [t.wp]) i.ym.le,
    by linarith only [le_max_left (Y S.h - t.w) (0:ℝ)]⟩

theorem lower_slice :
    (H-t.h)*depth S.h t.w + excess P (S.h + depth S.h t.w) ≤ excess P S.h := by
  rcases i.second with h|h
  · rw [depth,max_eq_right (by unfold Y; linarith)]
    simp
  have h₁ := i.depth_range.1
  have hb : H-t.h ≤ block P (S.h+depth S.h t.w) ∨ depth S.h t.w = 0 := by
    rcases le_total (Y S.h - t.w) 0 with hy|hy
    · exact .inr (max_eq_right hy)
    left
    rw [depth,max_eq_left hy,show S.h + (Y S.h-t.w) = W-S.h-t.w by unfold Y; ring]
    linarith only [h]
  rcases hb with hb|hb
  · have b := block_slice P (le_add_of_nonneg_right h₁ : S.h ≤ S.h + depth S.h t.w)
    linarith only [b,mul_le_mul_of_nonneg_right hb h₁]
  · rw [hb]; simp

theorem two_slices :
    max (H-S.w-width (t :: R)) 0 * (Y S.h - depth S.h t.w) +
      (H-t.h)*depth S.h t.w ≤ excess P S.h := by
  have b := i.depth_range.2.1
  have le := max_le i.first.le (block_nn P (W-S.h))
  have h := block_area P (show S.h+depth S.h t.w ≤ W-S.h by unfold Y at b; linarith)
  have hg := mul_le_mul_of_nonneg_right le (sub_nonneg.mpr b)
  unfold Y at hg ⊢
  linarith only [i.lower_slice,h,hg]

/-- The sum of kᵢ(vᵢ−t) is written as area minus t times total width. -/
theorem two_heights :
    t.w * max (S.h + width (t :: R) - H) 0 +
      (S.h-t.h)*depth S.h t.w + (area (t :: R) - width (t :: R)*t.w) ≤ pool S.h := by
  let K := width (t :: R)
  let y := depth S.h t.w
  have a : 0 ≤ Y S.h-y := sub_nonneg.mpr i.depth_range.2.1
  have b : Y S.h-y ≤ t.w := by dsimp [y]; linarith only [i.depth_range.2.2]
  have le : H-S.h-K ≤ max (H-S.w-K) 0 :=
    le_trans (by linarith only [i.su]) (le_max_left _ _)
  have h := i.two_slices
  have g := i.paid
  change t.w * max (S.h+K-H) 0 + (S.h-t.h)*y + (area (t::R)-K*t.w) ≤ _
  change max (H-S.w-K) 0 * (Y S.h-y) + (H-t.h)*y ≤ _ at h
  rcases le_total (S.h+K-H) 0 with hk|hk
  · rw [max_eq_right hk]
    linarith only [h,g,mul_le_mul_of_nonneg_right le a,
      mul_le_mul_of_nonneg_left b (show 0 ≤ K from width_nn _)]
  · rw [max_eq_left hk]
    linarith only [h,g,mul_nonneg (le_max_right (H-S.w-K) 0) a,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr i.uh.le)]

theorem twice : Y S.h < 2*t.w := by
  by_contra! bad
  have hy : t.w ≤ depth S.h t.w := le_trans (by linarith only [bad]) (le_max_left _ _)
  have h₁ : δ < S.h-t.w := by
    have h := i.lo
    unfold α at h
    unfold Y at bad
    unfold δ
    linarith only [h,bad,Whi,Hlo,Clo]
  have c := mul_lt_mul i.dt h₁.le dpos t.wn
  have h := i.two_heights
  rw [area_cons,width_cons,Tile.area] at h
  have n := mul_nonneg t.wn (le_max_right (S.h+(t.w+width R)-H) (0:ℝ))
  linarith only [c,dsq,h,i.remain,pool_le S.h,n,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr i.vu)]

theorem shorter : depth S.h t.w < t.w :=
  max_lt (by linarith only [i.twice]) t.wp

end Tests
end Universal
