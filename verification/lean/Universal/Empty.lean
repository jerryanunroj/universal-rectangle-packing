import Universal.Finish

/-! # When no large pieces remain above the first leader -/

noncomputable section
namespace Universal.Alg

variable {P T R A B N l r : Tiles} {S F : Tile} {d L : ℝ} {M : Model} {n : ℕ}

def larger (g : Grid M n) (i : Trial P S T F W H n)
    (k : Groups P S T F R d A B []) (j : Pivot P S F L) (hs : F = S)
    (perm : (l ++ r).Perm R) (sm : Small (gap P) S.h l) (v : Plan l (gap P) S.h)
    (paid : d^2/2 < area l) (half : Plan A (gap P/2) S.h) (whole : Plan B (gap P) S.h) :
    Job M n 13 (Answer P S T) := by
  let t := Trial.tryFlat g i (k.front perm) sm v
  cases t.val with
  | yes h => exact ⟨h,t.bill.up⟩
  | no f =>
    have room : Room P [] F L := by
      obtain ⟨q,hq,_,fail⟩ := f
      exact k.empty_room j (k.empty_of_failure j hs hq paid fail)
    let w := finish M n k j room half whole (by have := i.size;omega)
      (Nat.zero_le _) (Nat.zero_le _)
    exact ⟨w.val,t.bill.plus w.bill⟩

def empty (g : Grid M n) (i : Trial P S T F W H n)
    (k : Groups P S T F R d A B []) (j : Pivot P S F L)
    (half : Plan A (gap P/2) S.h) (whole : Plan B (gap P) S.h) :
    Job M n 14 (Answer P S T) := by
  have ht := k.parts
  rw [List.append_nil] at ht
  have sm : Small (gap P) S.h (A ++ B) := List.forall_mem_append.mpr ⟨k.smallA,k.smallB⟩
  have eq := k.leader_eq (fun p hp => (sm _ (ht.mem_iff.mpr hp)).2.2)
  let b := Bill.scans M n 30
  if h : area (A ++ B) ≤ allowance P S F then
    have pm : (A ++ B ++ [F]).Perm (S :: T) :=
      List.perm_append_comm.trans ((ht.cons F).trans k.perm)
    let v := Trial.gapPlan g i pm sm (by linarith only [h,allowance_le k.toLong,eps_pos])
    let z := singleTest M i.toStart .long i.pw (n := n) (by have := i.size;omega)
      (A ++ B) [F.turn] (by simp [Few,limit]) v.val F.w k.uh.le (by simp)
      (by rw [bag_append,bag_perm ht,← bag_perm k.perm];simp [add_comm])
    refine ⟨?_,((v.bill.plus z.bill).plus b).up⟩
    cases z.val with
    | yes ans => exact ans
    | no c =>
      simp only [width_cons,width_nil,add_zero,Tile.turn_w] at c
      change W-F.h < block P (Z F) at c
      exact False.elim (by linarith only [c,k.leader_room])
  else
    rw [area_append] at h
    if a : area B ≤ area A then
      let t := larger g i k j eq ht k.smallA
        (half.mono (by linarith only [k.gp]) le_rfl)
        (by linarith only [k.root,h,a]) half whole
      exact ⟨t.val,b.plus t.bill⟩
    else
      let t := larger g i k j eq (List.perm_append_comm.trans ht) k.smallB whole
        (by linarith only [k.root,h,a]) half whole
      exact ⟨t.val,b.plus t.bill⟩

end Universal.Alg
