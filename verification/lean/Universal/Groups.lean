import Universal.LongRow
import Universal.Short
import Universal.Rates
import Universal.Slide

/-! # The two groups and the cost of the marked lines -/

noncomputable section
namespace Universal

structure Groups (P : Tiles) (S : Tile) (T : Tiles) (F : Tile) (R : Tiles) (d : ℝ)
    (A B N : Tiles) : Prop extends Long P S T F R d where
  leader_room : block P (Z F) + F.h ≤ W
  parts : (A ++ B ++ N).Perm R
  smallA : Small (gap P) S.h A
  smallB : Small (gap P) S.h B
  large : ∀ p ∈ N, gap P < p.w
  half : Fits A (gap P/2) S.h
  whole : Fits B (gap P) S.h

variable {P T R A B N l r : Tiles} {S F : Tile} {d L : ℝ}

theorem Long.front (i : Long P S T F R d) (perm : (l ++ r).Perm R) :
    (l ++ F :: r).Perm (S :: T) := List.perm_middle.trans ((perm.cons F).trans i.perm)

theorem Long.groups (i : Long P S T F R d) (bad : Bad P S T) : ∃ A B N, Groups P S T F R d A B N := by
  obtain ⟨small,N,perm,u,large⟩ := split (fun p => p.w ≤ gap P) R
  obtain ⟨A,B,sub,ha,hb⟩ := split (fun p => gap P < p.h) small
  have part := (sub.append_right N).trans perm
  have pa : (A ++ (B ++ N)).Perm R := by rwa [← List.append_assoc]
  have pb : (B ++ (A ++ N)).Perm R := (List.perm_append_comm_assoc B A N).trans pa
  have hsm : Small (gap P) S.h small := by
    intro p h
    have t := i.rem p (perm.mem_iff.mp (List.mem_append_left _ h))
    exact ⟨t.1,t.2,u p h⟩
  have sa := hsm.sub (a := A) (fun p hp => sub.mem_iff.mp (List.mem_append_left _ hp))
  have sb := hsm.sub (a := B) (fun p hp => sub.mem_iff.mp (List.mem_append_right _ hp))
  have h₁ := bad.too_small i.lead .long i.pw i.uh i.target i.gap_ok (i.front pa)
    sa (.inl ha)
  have h₂ := bad.too_small i.lead .long i.pw i.uh i.target i.gap_ok (i.front pb)
    sb (.inr (.inl fun p hp => le_of_not_gt (hb p hp)))
  exact ⟨A,B,N,i,i.first_fits bad,part,sa,sb,fun p hp => lt_of_not_ge (large p hp),
    i.gap_ok.half_fit sa h₁.le ha,i.gap_ok.small_fit sb h₂.le⟩

namespace Groups
variable (i : Groups P S T F R d A B N)
include i

theorem sizes (p : Tile) (hp : p ∈ N) : gap P < p.w ∧ p.w ≤ p.h ∧ p.h ≤ S.h :=
  ⟨i.large p hp,i.rem p (i.parts.mem_iff.mp (List.mem_append_right _ hp))⟩

theorem price_marks (j : Pivot P S F L) (hne : N ≠ []) :
    excess P (Z F) + (S.h-Δ)*(L-S.h) + d*span P N (Z F) ≤ d^2 := by
  obtain ⟨Q,perm,crash⟩ := i.crash
  have cap := i.charge_le (a := []) ((perm.cons F).trans i.perm)
  rw [area_nil] at cap
  have c : slack P W S.h (Z F) (flat Q) ≤ eta P S F W H := by
    linarith only [cap,excess_nn P (Z F)]
  have flatR : ∀ p ∈ flat Q, p.h ≤ p.w :=
    fun p h => (i.rem p.turn (perm.mem_iff.mp (mem_flat.mp h))).1
  have prof : ∀ y, over N y ≤ block (flat Q) (max y (gap P)) := by
    intro y
    rw [block_flat,over_perm perm,← over_perm i.parts,over_append,over_max i.large]
    exact le_add_of_nonneg_left (over_nn _ _)
  have large : ∀ p ∈ N, gap P < p.w ∧ p.w ≤ p.h :=
    fun p hp => ⟨i.large _ hp,(i.sizes p hp).2.1⟩
  have hg : S.h-F.h+d ≤ gap P := by linarith only [i.length,i.hw]
  have rsv : ∀ y, y < gap P → S.h-F.h ≤ over N y :=
    fun y hy => by linarith only [over_before large hne hy,hg,i.dp]
  obtain ⟨U,hU,hn,high,cov⟩ := realign crash i.uh i.wu' i.leader_room flatR i.gp
    (by linarith only [i.cap,sq_pos_of_pos i.gp]) i.block_cost c i.hpos.le prof rsv
  have g := price (sub_nonneg.mpr j.high) (sub_le_sub_left j.low _) i.gn i.wu'
    (by linarith only [i.height_bound,i.hw] : Δ+d ≤ F.h)
    (fun y hy => j.past (Z F-y) (by linarith only [hy])) hU hn high
    (bonus large hne i.wu' i.dp.le hg hn high P (Z F)) cov
  rw [i.root,allowance]
  linarith only [g,cap]

end Groups

namespace Long
variable (i : Long P S T F R d)
include i

theorem empty_of_failure (j : Pivot P S F L) (eq : F = S)
    (perm : (l ++ F :: r).Perm (S :: T)) (paid : d^2/2 < area l)
    (fail : Crash P W S.h (Z F) F.h (flat r)) :
    excess P (Z F) + (S.h-Δ)*(L-S.h) < d^2/2 := by
  have cap := i.charge_le perm
  have hh : F.h = S.h := by rw [eq]
  have he : eta P S F W H = d^2 := by rw [i.root,allowance,hh,sub_self,zero_mul,sub_zero]
  rw [hh] at fail
  have hl := empty_price (sub_nonneg.mpr j.high) (sub_le_sub_left j.low _) i.du.le
    (fun y hy => j.past (Z F-y) (by linarith only [hy])) fail
  linarith only [cap,hl,he,paid]

theorem empty_group_bound (bad : Bad P S T) (j : Pivot P S F L) (eq : F = S) (perm : (l ++ r).Perm R)
    (sm : Small (gap P) S.h l) (fit : Fits l (gap P) S.h) (paid : d^2/2 < area l) :
    excess P (Z F) + (S.h-Δ)*(L-S.h) < d^2/2 := by
  obtain ⟨q,pp,_,_,fail⟩ := bad.rerun i.lead .long i.pw (i.front perm)
    (fun p hp => (sm p hp).2.2) fit
  exact i.empty_of_failure j eq ((pp.append_left l).trans (i.front perm)) paid fail

end Long

theorem Groups.no_marks (i : Groups P S T F R d A B []) (bad : Bad P S T) (j : Pivot P S F L) :
    excess P (Z F) + (S.h-Δ)*(L-S.h) < d^2/2 := by
  have ht := i.parts
  rw [List.append_nil] at ht
  have sm : Small (gap P) S.h (A ++ B) := List.forall_mem_append.mpr ⟨i.smallA,i.smallB⟩
  have eq := i.leader_eq (fun p hp => (sm _ (ht.mem_iff.mpr hp)).2.2)
  by_cases h : area (A ++ B) ≤ d^2
  · have fit := i.gap_ok.small_fit sm h
    have c := bad.crowded .long i.pw fit (l := [F.turn]) (h := F.w) i.uh.le (by simp)
      (by rw [bag_append,bag_perm ht,← bag_perm i.perm]; simp [add_comm])
    simp only [width_cons,width_nil,add_zero,Tile.turn_w] at c
    change W-F.h < block P (Z F) at c
    linarith only [c,i.leader_room]
  rw [area_append] at h
  rcases lt_or_ge (d^2/2) (area A) with hh|hh
  · exact i.empty_group_bound bad j eq ht i.smallA
      (i.half.mono (by linarith only [i.gp]) le_rfl) hh
  exact i.empty_group_bound bad j eq (List.perm_append_comm.trans ht) i.smallB i.whole
    (by linarith only [h,hh])

end Universal
