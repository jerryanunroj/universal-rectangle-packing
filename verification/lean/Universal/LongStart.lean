import Universal.Construct
import Universal.Columns

/-! # The vertical cut and the blocked leader on the longer base -/

noncomputable section
namespace Universal.Alg

variable {P T R : Tiles} {S F : Tile} {d : ℝ} {M : Model} {n : ℕ}

theorem asLong (i : Trial P S T F W H n) (p : H < width P)
    (fail : Failure P S T F W H []) (perm : (F :: R).Perm (S :: T)) :
    Long P S T F R (Real.sqrt (allowance P S F)) := by
  have hz := positive_depth i.toStart p i.lead (fail.positive i)
  have pos : 0 < allowance P S F := by
    have h := fail.saving i hz
    rw [area_nil] at h
    unfold allowance
    linarith only [h,excess_nn P (H-F.w),
      mul_le_mul_of_nonneg_left i.gs.le (sub_nonneg.mpr (i.tail _ i.lead.mem).2)]
  obtain ⟨r,pm,_,crash⟩ := fail
  have hs : r.Perm R := List.Perm.cons_inv ((show (F :: r).Perm (S :: T) from pm).trans perm.symm)
  exact ⟨i.toStart,p,i.lead,perm,⟨r,hs,crash⟩,Real.sqrt_pos.mpr pos,Real.sq_sqrt pos.le⟩

theorem asPivot (i : Long P S T F R d) (k : Cut P H) :
    Pivot P S F k.item.h := by
  have past : ∀ y, y < k.item.h → H < block P y := by
    intro y hy
    rw [← block_perm k.perm,block_append,block_full (fun x h => hy.trans_le (k.tall x h)),
      block_cons,ite_eq_left hy]
    linarith only [k.cross,block_nn k.post y]
  refine ⟨(i.row _ k.mem).1,?_,?_,past⟩
  · by_contra! h
    exact (not_lt.mpr i.reach.le (past _ h))
  · have hc : ∀ t ∈ k.item :: k.post, t.h ≤ k.item.h :=
      List.forall_mem_cons.mpr ⟨le_rfl,k.short⟩
    rw [← block_perm k.perm,block_append,block_zero hc,add_zero]
    exact (block_le _ _).trans k.fits

theorem allowance_le (i : Long P S T F R d) : allowance P S F ≤ eta P S F W H :=
  sub_le_self _ (mul_nonneg (sub_nonneg.mpr i.wu') i.gn)

def blocked (g : Grid M n) (i : Trial P S T F W H n)
    (j : Long P S T F R d) (bad : W < block P (Z F) + F.h) :
    Job M n 6 (Answer P S T) := by
  obtain ⟨all,_,price,lt,cap⟩ := j.blocked bad
  have front : (R ++ [F]).Perm (S :: T) := List.perm_append_comm.trans j.perm
  let rg := Trial.gapPlan g i front
    (fun p hp => ⟨(j.rem p hp).1,(j.rem p hp).2,all p hp⟩)
    (by linarith only [price,j.root,allowance_le j,eps_pos])
  let t := slice P (Z F)
  have len := t.perm.length_eq
  rw [List.length_append] at len
  let left := turnBox M n t.a (W-S.h) H (Z F) (by have := i.size;omega)
    lt (S.hn.trans j.uh.le) (t.excess_eq.trans_le cap)
    (fun p hp => j.hbound .long p (t.perm.mem_iff.mp (List.mem_append_left _ hp)))
    (t.width_eq.trans_le j.reach.le)
  have wb := width_perm t.perm
  rw [width_append] at wb
  have hB : width t.b + gap P ≤ S.h := by
    unfold gap
    linarith only [j.wu',bad,t.width_eq,wb]
  let col := (Plan.row le_rfl t.low).side (rg.val.mono le_rfl j.uh.le) (width_nn _) j.gn hB
  let bot : Plan [F] S.h F.w := (Plan.one (p := F) le_rfl j.wu').swap
  let right := bot.above col F.wn (S.hn.trans j.uh.le) (by unfold Z; linarith : F.w + Z F ≤ H)
  refine ⟨(left.val.side right (by linarith only [i.half,Wpos]) S.hn
    (by linarith : W-S.h + S.h ≤ W)).congr ?_,(rg.bill.plus left.bill).plus (.scans M n 40)⟩
  rw [bag_append (l := P),← bag_perm t.perm,← bag_perm j.perm]
  simp [add_left_comm,add_comm,add_assoc]

end Universal.Alg
