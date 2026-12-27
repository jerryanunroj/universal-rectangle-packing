import Universal.Trial

/-! # Flat trials with a fixed leader -/

noncomputable section
namespace Universal.Alg

variable {P T R A l r a : Tiles} {S F p : Tile} {B D u : ℝ} {M : Model} {n : ℕ}

namespace Trial
variable (i : Trial P S T F B D n) (perm : (a ++ F :: r).Perm (S :: T))
include i perm

theorem lengths : P.length + a.length + r.length + 1 ≤ n := by
  have h := i.size
  have := perm.length_eq
  simp only [List.length_append,List.length_cons] at *
  omega

theorem budget' : area P + area a + F.area + area r ≤ 1 := by
  have e := area_perm perm
  rw [area_append,area_cons,area_cons] at e
  linarith only [e,i.budget]

theorem rest : ∀ p ∈ r, p.w ≤ p.h ∧ p.h ≤ S.h ∧ p.w ≤ F.w := by
  intro p h
  have t := perm.mem_iff.mp (List.mem_append_right _ (List.Mem.tail _ h))
  exact ⟨(i.tail p t).1,(i.tail p t).2,i.lead.top p t⟩

def roundFlat (g : Grid M n) (i : Trial P S T F B D n)
    (perm : (a ++ F :: r).Perm (S :: T)) (bottom : Plan a (B-width P) S.h)
    (target : eta P S F B D+ε ≤ area a) : Job M n 4 (Answer P S T) := by
  have hs := i.lengths perm
  have ht := i.budget' perm
  have hF := i.tail F i.lead.mem
  have hcap := hF.1.trans (hF.2.trans i.side)
  let x := batch g false 1 le_rfl P (fun p hp =>
    ⟨(i.ordered _ hp).trans (i.row p hp).2,(i.row p hp).2,by simp⟩)
  have w : ∀ p ∈ flat r, p.w ≤ S.h := fun p hp => (i.rest perm _ (mem_flat.mp hp)).2.1
  let y := batch g false F.w hcap (flat r) (fun p hp =>
    ⟨(w p hp).trans i.side, (i.rest perm _ (mem_flat.mp hp)).2.2,by simp⟩)
  have len : (flat r).length = r.length := List.length_map _
  have t := x.both y g.npos (by omega) (by
    rw [area_flat];linarith only [ht,area_nn a,F.ap])
  rw [area_flat] at t
  let cur := Cursor.start (pads x.data) false D (fun _ => x.order)
  let v := sweep cur B S.h (unchanged F.turn) y.data
    (List.pairwise_cons.mpr ⟨y.cap,y.order⟩) (y.stand w)
  have wx := x.width_eq
  have ylen := y.length_eq
  have xlen : (pads x.data).length = P.length := pads_length.trans x.length_eq
  let b : Bill M n 1 := sweepBill v (by omega) (by omega) (by simp)
  refine ⟨?_,(((x.bill (by omega)).plus (y.bill (by omega))).plus b).plus (.scans M n 40)⟩
  cases v.result with
  | no h =>
    exfalso
    have k := shelf_bound (D := D) (p := F.turn) h hF.2 (i.uh.trans_le i.base.bounds.1)
      (x.tall fun p hp => (i.row _ hp).1)
    rw [wx,area_cons,Tile.turn_area,Tile.turn_w,Tile.turn_h] at k
    unfold eta at target
    linarith only [t,k,ht,target]
  | yes pack =>
    let row := tierSorted x.data x.order (fun p hp => (i.row _ (x.perm.mem_iff.mp hp)).2)
    let q := assembleAt row pack (bottom.mono (by rw [wx]) le_rfl) (wx.trans_le i.fits)
      (Hgt.le.trans i.base.bounds.2.2.1) S.hn (i.uh.le.trans i.base.bounds.2.2.1)
      (by simp)
    apply Plan.base i.base
    apply q.congr
    rw [List.append_assoc,bag_append,bag_perm x.perm,bag_append (l := P),← bag_perm perm]
    simp only [raw_cons,unchanged,bag_append,bag_cons,Tile.turn_shape,bag_perm y.perm,bag_flat]

end Trial

/-- Reinsert unused thin records after the last solid piece of a
failed trial. This enlarges neither a leader nor a failed block. -/
theorem extendCrash {z v : ℝ} (f : Crash P B u z v l) (t : Tiles)
    (solid : ∀ p ∈ l, ε < p.h) (thin : ∀ p ∈ t, p.h ≤ ε) :
    Crash P B u z v (l ++ t) := by
  induction f with
  | stop bad => exact .stop bad
  | @step z w a k r fl room force tall short small _ ih =>
    simp only [List.forall_mem_append,List.forall_mem_cons] at solid
    rw [List.append_assoc,List.cons_append]
    exact .step fl room force tall
      (List.forall_mem_append.mpr ⟨short,fun p hp => (thin p hp).trans solid.2.1.le⟩)
      small (ih solid.2.2)

def Failure (P : Tiles) (S : Tile) (T : Tiles) (F : Tile) (B D : ℝ) (a : Tiles) :=
  ∃ r : Tiles, (a ++ F :: r).Perm (S :: T) ∧ S ∈ F :: r ∧
    Crash P B S.h (D-F.w) F.h (flat r)

def solidFlat {t : Tiles} (M : Model) (i : Trial P S T F B D n)
    (perm : (a ++ t ++ F :: r).Perm (S :: T)) (sm : Small (B-width P) S.h (a ++ t))
    (bottom : Plan (a ++ t) (B-width P) S.h) (sol : Solid r) (thin : ∀ p ∈ t, Thin p) :
    Job M n 4 (Verdict (Answer P S T) (Failure P S T F B D a)) := by
  have h := i.lengths perm
  have budget := i.budget' perm
  have few : Few r := count_solid sol (fun p hp => (i.rest perm p hp).1)
    (by linarith only [budget,area_nn P,area_nn (a ++ t),F.ap])
  let z := bands (flat r) ((flat r).map Tile.h)
  have len : (flat r).length = r.length := List.length_map _
  have hz := z.perm.length_eq.trans len
  have room : ∀ p ∈ z.data, p.w ≤ S.h :=
    fun _ hp => (i.rest perm _ (mem_flat.mp (z.perm.mem_iff.mp hp))).2.1
  have ord : Desc Tile.h (F.turn :: z.data) :=
    List.pairwise_cons.mpr ⟨fun _ hp =>
      (i.rest perm _ (mem_flat.mp (z.perm.mem_iff.mp hp))).2.2,z.exact⟩
  let test := exactTest M i.toStart i.base i.fits (n := n) (by omega) (by omega)
    (hz.trans_le few) (a ++ t) bottom F.turn ord room (by
      rw [← bag_perm perm]
      simp [bag_perm z.perm])
  refine ⟨?_,(z.bill (by omega) (by rw [List.length_map,len];exact few)).plus test.bill⟩
  cases test.val with
  | yes pack => exact .yes pack
  | no fail =>
    have pf : (flat z.data).Perm r := (z.perm.map Tile.turn).trans (List.Perm.of_eq flat_flat)
    have e := ((pf.cons F).append_left (a ++ t)).trans perm
    have e' : (a ++ F :: (flat z.data ++ t)).Perm (S :: T) := by
      apply List.Perm.trans _ e
      rw [List.append_assoc]
      apply List.Perm.append_left
      exact (List.perm_append_comm.cons F).trans List.perm_middle.symm
    refine .no ⟨flat z.data ++ t,e',?_,?_⟩
    · rcases List.mem_append.mp (e'.mem_iff.mpr (by simp : S ∈ S :: T)) with ha|hs
      · linarith only [(sm S (List.mem_append_left _ ha)).2.2,i.cross,i.base.bounds.2.1]
      exact hs
    · rw [flat_append,flat_flat]
      exact extendCrash fail (flat t)
        (fun _ h => sol _ (mem_flat.mp (z.perm.mem_iff.mp h)))
        (fun _ h => thin _ (mem_flat.mp h))

end Universal.Alg
