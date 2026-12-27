import Universal.ShortBounds

/-! # Putting every small piece in the gap on the short base -/

noncomputable section
namespace Universal

variable {P T A N R l a r : Tiles} {S F : Tile} {B D h : ℝ}

/-- A single proposed shelf, with additional space allowed above any
member. Its failure gives the width of the obstruction. -/
theorem Bad.crowded (i : Bad P S T) (base : Base B D) (hp : width P ≤ B)
    (ha : Fits a (B-width P) S.h) (hh : S.h ≤ D-h) (hl : ∀ p ∈ l, p.h ≤ h)
    (eq : bag (a ++ l) = bag (S :: T)) : B - width l < block P (D-h) := by
  by_contra! hfit
  have t := free_row (B := B) (D := D) (P := P) l hh
    (fun p hx => by linarith only [hl p hx]) (by linarith only [hfit])
  apply i.rejectBase base (assemble hp (i.hbound base) S.hn (i.uh.le.trans base.bounds.2.2.1)
    ha (t.mono fun _ hz => hz.1))
  rw [List.append_assoc,bag_append,eq,bag_append]

theorem Start.reorder (i : Start P S T) (perm : l.Perm T) : Start P S l := by
  have ph := perm.cons S
  exact ⟨i.row,i.ordered,fun t h => i.tail t (ph.mem_iff.mp h),i.side,by rw [area_perm perm]; exact i.budget,
    i.pw,i.cross⟩

theorem Bad.reorder (i : Bad P S T) (perm : l.Perm T) : Bad P S l := by
  have ph := perm.cons S
  exact ⟨i.toStart.reorder perm,fun h => i.no (h.perm (ph.append_left P))⟩

structure Short (P : Tiles) (S : Tile) (A N : Tiles) : Prop extends Start P S (A ++ N) where
  lo : α < S.h
  floor : δ < q P
  near : S.h-q P < 4*Δ/3
  small : Small (q P) S.h A
  large : ∀ t ∈ N, q P < t.w
  fit : Fits A (q P) S.h
  allowance : area A ≤ pool S.h - α*(S.h-Δ-q P)

theorem Bad.short (i : Bad P S T) (hp : width P ≤ H) : ∃ A N, Short P S A N ∧ Bad P S (A ++ N) := by
  obtain ⟨F,f⟩ := find_leader S T
  obtain ⟨r,perm,hs,_,fail⟩ := i.test f .short hp
  have hz : S.h < W-F.w := by
    obtain ⟨_,_,h,g⟩ := i.lb f
    linarith only [h,g,i.half]
  have pos : 0 < eta P S F H W - (S.h-F.h)*S.w := by
    have t := i.saving (a := []) f hz perm hs fail
    rw [area_nil] at t
    linarith only [t,excess_nn P (W-F.w)]
  obtain ⟨hu,_,ht⟩ := short_allowance i.toStart f pos
  let d := Real.sqrt (eta P S F H W - (S.h-F.h)*S.w)
  have he : d^2 = eta P S F H W - (S.h-F.h)*S.w := Real.sq_sqrt pos.le
  have dp : 0 < d := Real.sqrt_pos.mpr pos
  have hq : q P ≤ S.h - Δ := by rw [q_eq]; linarith only [i.gu]
  obtain ⟨hq',h₁,g,h₂⟩ := short_gap hu.le i.half.le dp hq (he.trans_le ht)
  obtain ⟨A,N,hA,hsm,hl⟩ := split (fun p => p.w ≤ q P) T
  have small : Small (q P) S.h A :=
    i.small (fun p h => .tail _ (hA.mem_iff.mp (List.mem_append_left _ h))) hsm
  have p' : (A ++ S :: N).Perm (S :: T) := List.perm_middle.trans (hA.cons S)
  have bound := i.too_small f .short hp hz he.ge g p' small (.inr (.inr h₂))
  exact ⟨A,N,⟨i.toStart.reorder hA,hu,hq',h₁,small,fun t hx => lt_of_not_ge (hl t hx),
    g.small_fit small bound.le,bound.le.trans (he.trans_le ht)⟩,i.reorder hA⟩

namespace Short
variable (i : Short P S A N)
include i

theorem qp : 0 < q P := dpos.trans i.floor
theorem pshort : width P < H := sub_pos.mp i.qp
theorem qs : q P < S.w := by rw [q_eq]; linarith only [i.gs,Dpos]
theorem ym : 0 < Y S.h := by unfold Y; linarith only [i.half]
theorem limits (t : Tile) (ht : t ∈ N) :
    δ < t.w ∧ q P < t.w ∧ t.w ≤ t.h ∧ t.h ≤ S.h :=
  ⟨i.floor.trans (i.large _ ht),i.large _ ht,i.tail _ (.tail _ (List.mem_append_right _ ht))⟩
theorem paid : excess P S.h + area N < (H-S.h)*Y S.h + pool S.h := by
  have h := i.reserve
  rw [area_append] at h
  linarith only [pool_id S.h,h,area_nn A]
theorem reorder_large (perm : R.Perm N) : Short P S A R :=
  ⟨i.reorder (perm.append_left A),i.lo,i.floor,i.near,i.small,
   fun t ht => i.large t (perm.mem_iff.mp ht),i.fit,i.allowance⟩

end Short
end Universal
