import Universal.StripJob
import Universal.Allowance

/-! # Exact trials and the one rounded shelf trial

The leader is kept separate throughout. No condition on the rounded
failures will be used except the strict shelf inequality. -/

noncomputable section
namespace Universal.Alg

variable {P T R A l r a : Tiles} {S F p : Tile} {B D u : ℝ} {M : Model} {n : ℕ}

abbrev Answer (P : Tiles) (S : Tile) (T : Tiles) := Plan (P ++ S :: T) W H

structure Trial (P : Tiles) (S : Tile) (T : Tiles) (F : Tile) (B D : ℝ) (n : ℕ) : Prop
    extends Start P S T where
  lead : Leader S T F
  base : Base B D
  fits : width P ≤ B
  margin : 2*eta P S F B D + S.h^2/8 < (B-width P)*S.h - 1/100
  count : (P ++ S :: T).length ≤ n

theorem Trial.size (i : Trial P S T F B D n) : P.length + T.length + 1 ≤ n := by
  have := i.count; simp only [List.length_append,List.length_cons] at this;omega

theorem Trial.gap_small (i : Trial P S T F B D n)
    (he : 0 < eta P S F B D + ε) : ε < B-width P := by
  have t := i.margin
  unfold ε at *
  linarith only [he,t,mul_le_of_le_one_right (sub_nonneg.mpr i.fits) i.side,sq_nonneg S.h]

def exactTest (M : Model) (i : Start P S T) (base : Base B D) (hp : width P ≤ B)
    (count : P.length ≤ n) (len : l.length ≤ n) (few : Few l)
    (a : Tiles) (g : Plan a (B-width P) S.h) (p : Tile)
    (ord : Desc Tile.h (p :: l)) (sm : ∀ q ∈ l, q.w ≤ S.h)
    (eq : bag (a ++ p :: l) = bag (S :: T)) :
    Job M n 3 (Verdict (Answer P S T) (Crash P B S.h (D-p.h) p.w l)) := by
  let s := l.map unchanged
  have er : raw s = l := raw_unchanged l
  have ep : pads s = l := pads_unchanged l
  let cur := Cursor.start P true D (by simp)
  let v := sweep cur B S.h (unchanged p) s
    (by rw [pads_cons,ep];exact ord) (by rwa [ep])
  have len' : s.length = l.length := List.length_map _
  let b : Bill M n 1 := sweepBill v count (len'.trans_le len) (fun _ => len'.trans_le few)
  cases v.result with
  | no h =>
    rw [ep] at h
    exact ⟨.no h,b.up⟩
  | yes pack =>
    let z := pack.data.map Place.y
    have hz : z.length = l.length+1 := by
      rw [show z.length = pack.data.length from List.length_map _,pack.length,raw_length,
        List.length_cons,len']
    let row := tierBands z P fun q hq => (i.row q hq).2
    let j := assembleAt row pack g hp (Hgt.le.trans base.bounds.2.2.1) S.hn
      (i.uh.le.trans base.bounds.2.2.1) (fun _ h => List.mem_map_of_mem h)
    have hh : 100*(P.length+1)*(z.length+1) ≤ quota n := by
      have hl : z.length ≤ limit+1 := hz.trans_le (Nat.add_le_add_right few _)
      have t := Nat.mul_le_mul (Nat.mul_le_mul_left 100 (Nat.add_le_add_right count 1))
        (Nat.add_le_add_right hl 1)
      exact t.trans (by unfold quota limit;omega)
    refine ⟨.yes (Plan.base base (j.congr ?_)),
      (b.plus (.ticksOnly _ hh)).plus (.scans M n 30)⟩
    rw [List.append_assoc,raw_cons,er]
    exact congrArg (bag P + ·) eq |> fun h => by simpa only [bag_append,unchanged] using h

def singleTest (M : Model) (i : Start P S T) (base : Base B D) (hp : width P ≤ B)
    (count : P.length ≤ n) (a l : Tiles) (few : Few l) (g : Plan a (B-width P) S.h) (h : ℝ)
    (hh : S.h ≤ D-h) (hl : ∀ p ∈ l, p.h ≤ h) (eq : bag (a ++ l) = bag (S :: T)) :
    Job M n 2 (Verdict (Answer P S T) (B - width l < block P (D-h))) := by
  let cost := Bill.scans M n 30
  if fail : B-width l < block P (D-h) then
    exact ⟨.no fail,cost.up⟩
  else
    let z := D-h
    let s := l.map unchanged
    let r := line s (block P z) z h (by rw [show pads s = l from pads_unchanged _];exact hl)
    let top : Canvas l (Free P B D S.h) := by
      apply (r.congr (congrArg bag (raw_unchanged l))).mono
      intro q hq
      rw [show pads s = l from pads_unchanged _] at hq
      exact ⟨(block_anti P hq.2.1).trans hq.1,hh.trans hq.2.1,
        hq.2.2.1.trans (by unfold z; linarith),by unfold z at hq;linarith only [hq.2.2.2]⟩
    let row := tierBands (top.data.map Place.y) P fun q hq => (i.row q hq).2
    let j := assembleAt row top g hp (Hgt.le.trans base.bounds.2.2.1) S.hn
      (i.uh.le.trans base.bounds.2.2.1) (fun _ h => List.mem_map_of_mem h)
    have pay := (bands P (top.data.map Place.y)).bill (M := M) count (by
      rw [List.length_map,top.length]; exact few)
    refine ⟨.yes (Plan.base base (j.congr ?_)),
      cost.plus pay⟩
    rw [List.append_assoc,bag_append,eq,bag_append]

end Universal.Alg
