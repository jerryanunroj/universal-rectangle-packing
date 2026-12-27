import Universal.LongBounds

/-! # The first leader on the longer base

The pivot is specified by two inequalities on the row profile. This
description accommodates ties among the long sides. -/

noncomputable section
namespace Universal

structure Pivot (P : Tiles) (S F : Tile) (L : ℝ) : Prop where
  low : S.h ≤ L
  high : L ≤ Z F
  left : block P L ≤ H
  past : ∀ y, y < L → H < block P y

variable {P T R a r : Tiles} {S F : Tile} {d : ℝ}

namespace Long
variable (i : Long P S T F R d)
include i

theorem funds (perm : (a ++ F :: r).Perm (S :: T)) :
    area a + excess P S.h + area r ≤ (W-S.h)*(Z F-S.h) + eta P S F W H := by
  have h := area_perm perm
  simp only [area_append,area_cons,Tile.area] at h
  have b := i.budget
  rw [i.pa, Tile.area] at b
  unfold eta Z
  linarith only [b,h]

theorem charge_le (perm : (a ++ F :: r).Perm (S :: T)) :
    area a + excess P (Z F) + slack P W S.h (Z F) (flat r) ≤ eta P S F W H := by
  rw [slack_high _ _ _ i.uh.le,area_flat]
  linarith only [i.funds perm]

theorem reach : block P (Z F) < H := by
  by_contra! high
  have hz := S.hp.trans i.uh
  have h₁ := block_slice P hz.le
  have h₂ := area_eq (l := P) (z := 0) (fun p _ => p.hn)
  have h₃ := excess_of_block (Hpos.trans_le high)
  have ha := area_perm i.perm
  rw [area_cons,area_cons,Tile.area] at ha
  have h₄ := mul_le_mul_of_nonneg_right high hz.le
  have h₅ := i.budget
  have h₆ : 1 ≤ H*(Z F) + F.w*F.h := by
    unfold Z
    linarith only [Hsq,sq_nonneg (F.w-H/2),mul_le_mul_of_nonneg_left i.hw F.wn]
  linarith only [h₁,h₂,h₃,ha,h₄,h₅,h₆,area_nn R]

theorem leader_eq (sm : ∀ p ∈ R, p.w ≤ gap P) : F = S := by
  rcases List.mem_cons.mp (i.perm.mem_iff.mpr (by simp : S ∈ S :: T)) with he|he
  · exact he.symm
  exact (not_le.mpr i.gs (sm _ he)).elim

theorem blocked (bad : W < block P (Z F) + F.h) :
    (∀ p ∈ R, p.w ≤ gap P) ∧ F = S ∧ area R < d^2 ∧ Z F < W-S.h ∧
    excess P (Z F) ≤ (W-S.h-Z F)^2/2 := by
  have pay := i.funds (a := []) i.perm
  rw [area_nil] at pay
  have small : excess P (Z F) + area R < eta P S F W H := by
    have high : W-S.h < block P (Z F) := by linarith only [i.wu',bad]
    linarith only [pay,block_slice P i.uh.le,mul_lt_mul_of_pos_right high (sub_pos.mpr i.uh)]
  have all : ∀ p ∈ R, p.w ≤ gap P := by
    intro p hp
    by_contra! h
    have hv := (i.rem p hp).1
    have hh : gap P ^ 2 ≤ p.area := by
      rw [sq,Tile.area]
      exact mul_le_mul h.le (h.le.trans hv) i.gn p.wn
    linarith only [hh,le_area hp,small,excess_nn P (Z F),i.cap,sq_nonneg (gap P)]
  have fs := i.leader_eq all
  have ed : eta P S F W H = d^2 := by
    rw [i.root,allowance,fs,sub_self,zero_mul,sub_zero]
  have hc : d < W-S.h-Z F := by
    have ht := i.length
    unfold gap at ht
    unfold Z
    linarith only [ht,i.wide]
  have ht : excess P (Z F) ≤ (W-S.h-Z F)^2/2 := by
    have hm : 0 ≤ gap P - (S.h-F.w) := (i.dp.trans i.length).le
    have hv : gap P - (S.h-F.w) ≤ W-S.h-Z F := by
      unfold gap Z
      linarith only [i.wide]
    linarith only [i.square,small,area_nn R,ed,mul_self_le_mul_self hm hv]
  exact ⟨all,fs,by linarith only [small,ed,excess_nn P (Z F)],by linarith only [i.dp,hc],ht⟩

theorem first_fits (no : Bad P S T) : block P (Z F) + F.h ≤ W := by
  by_contra! bad
  obtain ⟨all,_,price,lt,cap⟩ := i.blocked bad
  have rg : Fits R (gap P) S.h :=
    i.gap_ok.small_fit (fun p hp => ⟨(i.rem p hp).1,(i.rem p hp).2,all p hp⟩)
      price.le
  obtain ⟨A,B,perm,ha,hb,hw,he⟩ := cut_height P (Z F)
  have left := turn_fit lt (S.hn.trans i.uh.le)
    (he.trans_le cap) (fun p hp => i.hbound .long p (perm.mem_iff.mp (List.mem_append_left _ hp)))
    (hw.trans_le i.reach.le)
  have wb := width_perm perm
  rw [width_append] at wb
  have hB : width B + gap P ≤ S.h := by
    unfold gap
    linarith only [i.wu',bad,hw,wb]
  have col := (Fits.row le_rfl hb).side (rg.mono le_rfl i.uh.le) (width_nn _) i.gn hB
  have bot : Fits [F] S.h F.w := (Fits.one (p := F) le_rfl i.wu').swap
  have right := bot.above col F.wn (S.hn.trans i.uh.le) (by unfold Z; linarith : F.w + Z F ≤ H)
  apply no.reject (left.side right (by linarith only [i.half,Wpos]) S.hn (by linarith))
  rw [bag_append (l := P),← bag_perm perm,← bag_perm i.perm]
  simp [add_left_comm,add_comm,add_assoc]

theorem pivot : ∃ L, Pivot P S F L := by
  obtain ⟨l,perm,ord⟩ := sorted Tile.h P
  obtain ⟨a,p,r,rfl,ha,hg⟩ := cross_width l Hpos.le
    (by rw [width_perm perm]; exact i.wide)
  obtain ⟨_,ht,hs⟩ := List.pairwise_append.mp ord
  have hx : ∀ p' ∈ a, p.h ≤ p'.h := fun p' hp => hs p' hp p (by simp)
  have past : ∀ y, y < p.h → H < block P y := by
    intro y hy
    rw [← block_perm perm,block_append,block_full (fun x h => hy.trans_le (hx x h)),
      block_cons,ite_eq_left hy]
    linarith only [hg,block_nn r y]
  refine ⟨p.h,(i.row p (perm.mem_iff.mp (List.mem_append_right _ (by simp)))).1,?_,?_,past⟩
  · by_contra! h
    exact (not_lt.mpr i.reach.le (past _ h))
  · have hc : ∀ t ∈ p :: r, t.h ≤ p.h := List.forall_mem_cons.mpr
      ⟨le_rfl,(List.pairwise_cons.mp ht).1⟩
    rw [← block_perm perm,block_append,block_zero hc,add_zero]
    exact (block_le _ _).trans ha

end Long
end Universal
