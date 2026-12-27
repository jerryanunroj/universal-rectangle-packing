import Universal.GapJob

/-! # Repeating an exact or rounded shelf trial after selecting a group -/

noncomputable section
namespace Universal.Alg

variable {P T l r a : Tiles} {S F : Tile} {B D d : ℝ} {M : Model} {n : ℕ}

theorem Failure.saving (f : Failure P S T F B D a)
    (i : Trial P S T F B D n) (hz : S.h < D-F.w) :
    area a + excess P (D-F.w) < eta P S F B D - (S.h-F.h)*S.w := by
  obtain ⟨r,perm,mem,fail⟩ := f
  exact i.toStart.saving i.lead hz perm mem fail

theorem Failure.positive (f : Failure P S T F B D [])
    (i : Trial P S T F B D n) : 0 < eta P S F B D := by
  obtain ⟨r,perm,mem,fail⟩ := f
  have h := shelf_bound (p := F.turn) (D := D) fail (i.tail _ i.lead.mem).2
    (i.uh.trans_le i.base.bounds.1) (fun t ht => (i.row t ht).1)
  have ha := area_perm perm
  simp only [area_append,area_nil,area_cons,area_flat,Tile.turn_w,Tile.turn_h,Tile.turn_area] at h ha
  unfold eta
  linarith only [i.budget,h,ha]

def recheck (g : Grid M n) (i : Group P S T F B D n d l)
    (perm : (l ++ r).Perm (S :: T)) (enough : i.target ≤ area l) :
    Job M n 13 (Answer P S T) := by
  let m := removeGroup g i perm enough
  let t := Trial.tryFlat g i.toTrial m.val.perm m.val.small m.val.fit
  refine ⟨?_,m.bill.plus t.bill⟩
  cases t.val with
  | yes h => exact h
  | no h =>
    exfalso
    linarith only [h.saving i.toTrial i.deep,i.saves,i.eq,m.val.enough,
      excess_nn P (D-F.w)]

def whole (g : Grid M n) (i : Group P S T F B D n d l)
    (perm : (l ++ r).Perm (S :: T)) (h : area l ≤ i.target) :
    Job M n 3 (Plan l (B-width P) S.h) :=
  Trial.gapPlan g i.toTrial perm i.small (by linarith only [h,i.less,eps_pos])

end Universal.Alg
