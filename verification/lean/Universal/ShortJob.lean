import Universal.AloneJob
import Universal.EdgeJob

/-! # The fast construction on the shorter base -/

noncomputable section
namespace Universal.Alg

variable {P A N T R : Tiles} {S F t : Tile} {M : Model} {n : ℕ}

theorem largeFew (i : Short P S A N) : Few N := by
  have h : ε < δ := by unfold δ ε;linarith only [Chi]
  apply count_solid (fun p hp => h.trans (i.limits p hp).1)
    (fun p hp => (i.limits p hp).2.2.1)
  have ha := i.budget
  rw [area_append] at ha
  linarith only [ha,area_nn P,area_nn A,S.ap]

def lastTwo (M : Model) (n : ℕ) (R : Tiles) (i : Tests P S A t R)
    (gap : Plan A (q P) S.h) (count : P.length ≤ n) :
    Job M n 2 (Answer P S (A ++ t :: R)) := by
  match R with
  | [] => exact one M n i gap count
  | [k] => exact two M n i gap count
  | _ :: _ :: _ => exact i.at_most_two.elim

def testLeast (M : Model) (n : ℕ) (i : Least P S A t R)
    (gap : Plan A (q P) S.h) (count : P.length + R.length + 2 ≤ n) :
    Job M n 8 (Answer P S (A ++ t :: R)) := by
  have few := largeFew i.toShort
  have small : Few (S :: t :: R) := by
    have eq : ε < q P := by
      have ht := i.floor
      unfold δ at ht; unfold ε; linarith only [ht,Chi]
    have low : Solid (S :: t :: R) :=
      List.forall_mem_cons.mpr ⟨eq.trans i.qs,fun p hp => eq.trans (i.large _ hp)⟩
    have hv : ∀ p ∈ S :: t :: R, p.w ≤ p.h :=
      List.forall_mem_cons.mpr ⟨i.su,fun p hp => (i.limits _ hp).2.2.1⟩
    apply count_solid low hv
    have ha := i.budget
    rw [area_append] at ha
    rw [area_cons]
    linarith only [ha,area_nn P,area_nn A]
  let v := singleTest M i.toStart .short i.pshort.le (n := n) (by omega) A (S :: t :: R)
    small gap S.h (by linarith only [i.half])
    (by
      simp only [List.forall_mem_cons]
      exact ⟨le_rfl,i.vu,fun p hp => (i.bound p hp).2.2⟩)
    (by simp [add_comm,add_left_comm])
  cases v.val with
  | yes ans => exact ⟨ans,v.bill.up⟩
  | no hc =>
    have h₁ : H-S.w-width (t :: R) < block P (W-S.h) := by
      rw [width_cons] at hc;linarith
    let a := bands R (R.map Tile.h)
    have ha := i.standing a.perm a.exact
    have len : (a.data ++ [t.turn]).length = (t :: R).length := by
      simp [a.perm.length_eq]
    let q := exactTest M i.toStart .short i.pshort.le (n := n) (by omega)
      (len.trans_le (by simp; omega)) (len.trans_le few) A gap S ha.1 ha.2 (by
        simp [bag_perm a.perm,add_comm,add_left_comm])
    let bill := a.bill (M := M) (n := n) (by omega) (by
      unfold Few at few;rw [List.length_cons] at few;rw [List.length_map];omega)
    let spent := (v.bill.plus bill).plus q.bill
    cases q.val with
    | yes ans => exact ⟨ans,spent.up⟩
    | no h₂ =>
      have j : Tests P S A t R := ⟨i,h₁,i.second_of_crash a.perm h₂⟩
      let v' := lastTwo M n R j gap (by omega)
      exact ⟨v'.val,spent.plus v'.bill⟩

def endShort (g : Grid M n) (i : Short P S A N) (gap : Plan A (q P) S.h)
    (len : P.length + A.length + N.length + 1 ≤ n) :
    Job M n 9 (Answer P S (A ++ N)) := by
  if e : N.isEmpty then
    have ht : N = [] := List.isEmpty_iff.mp e
    subst N
    exact (alone g i (by omega) gap).up
  else
    let m := top (fun p => -p.w) N (by simpa using e)
    have j : Least P S A m.p m.r :=
      ⟨i.reorder_large m.perm,fun p hp => neg_le_neg_iff.mp (m.high p hp)⟩
    have ht := m.perm.length_eq
    rw [List.length_cons] at ht
    let v := testLeast M n j gap (by omega)
    exact ⟨v.val.perm (((m.perm.append_left A).cons S).append_left P),
      v.bill.plus (.scans M n 20)⟩

def shortTarget (P : Tiles) (S F : Tile) := eta P S F H W - (S.h-F.h)*S.w

def afterShort (g : Grid M n) (i : Trial P S T F H W n)
    (failed : Failure P S T F H W []) : Job M n 14 (Answer P S T) := by
  have hz : S.h < W-F.w := by
    obtain ⟨_,_,h,hh⟩ := i.lb i.lead
    linarith only [h,hh,i.half]
  let L := shortTarget P S F
  have pos : 0 < L := by
    have h := failed.saving i hz
    rw [area_nil] at h
    exact (add_nonneg le_rfl (excess_nn P (W-F.w))).trans_lt h
  obtain ⟨hu,_,ht⟩ := short_allowance i.toStart i.lead pos
  let d := Real.sqrt L
  have he : d^2 = L := Real.sq_sqrt pos.le
  have dp : 0 < d := Real.sqrt_pos.mpr pos
  have hq : q P ≤ S.h - Δ := by rw [q_eq]; linarith only [i.gu]
  obtain ⟨hq',h₁,ok,h₂⟩ := short_gap hu.le i.half.le dp hq (he.trans_le ht)
  let m := parts T fun p => p.w ≤ q P
  have small : Small (q P) S.h m.yes :=
    i.small (fun p hp => .tail _ (m.yes_mem p hp)) m.good
  have pm : (m.yes ++ S :: m.no).Perm (S :: T) := List.perm_middle.trans (m.perm.cons S)
  have hL : L ≤ eta P S F H W :=
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr (i.tail _ i.lead.mem).2) S.wn)
  let j : Group P S T F H W n d m.yes :=
    ⟨i,ok,L,he.symm,hL,le_rfl,hz,small,.inr (.inr h₂)⟩
  let b := Bill.scans M n 40
  if e : L ≤ area m.yes then
    let t := recheck g j pm e
    exact ⟨t.val,t.bill.plus b⟩
  else
    have t := (lt_of_not_ge e).le
    let v := whole g j pm t
    have s : Short P S m.yes m.no :=
      ⟨i.toStart.reorder m.perm,hu,hq',h₁,small,fun p hp => lt_of_not_ge (m.bad p hp),
        v.val.fits,t.trans ht⟩
    have len := m.perm.length_eq
    rw [List.length_append] at len
    let w := endShort g s v.val (by have := i.size;omega)
    exact ⟨w.val.perm ((m.perm.cons S).append_left P),((b.plus v.bill).plus w.bill).up⟩

end Universal.Alg
