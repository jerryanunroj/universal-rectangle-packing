import Universal.Select

/-! # Reaching the target on an unsorted list

If the solid sublist falls short, a prefix of the thin list can
overshoot the target by at most epsilon. Otherwise use an exact
placement on the bounded solid sublist. -/

noncomputable section
namespace Universal.Alg

variable {M : Model} {n : ℕ} {l a r : Tiles} {L d b u : ℝ}

def gapStrip (M : Model) (n : ℕ) (l : Tiles) (g : Gap b u d) (len : l.length ≤ n) (few : Few l)
    (h : Small b u l) (m : Mode b u d l) (t : area l ≤ 3*d^2/2) :
    Job M n 3 (Plan l b u) := by
  if long : ∀ p ∈ l, b < p.h then
    exact ⟨bothLong g h (by linarith only [t,sq_nonneg d]) long,(Bill.scans M n 8).up⟩
  else if short : ∀ p ∈ l, p.h ≤ b then
    have hl : (7/5:ℝ)*d ≤ b := by nlinarith only [g.low,g.base,g.pos]
    exact exactStrip M n l b b u g.base le_rfl len few
      (fun p hp => ⟨(h p hp).1,short _ hp⟩) (by
        linarith only [mul_le_mul_of_nonneg_right g.span g.base.le,t,g.low,sq_nonneg d,
          mul_le_mul_of_nonneg_right hl g.pos.le])
  else
    have mo : 3*d ≤ u ∧ 3*d ≤ 2*b := (m.resolve_left long).resolve_left short
    let r := min u (2*b)
    have hr : 0 < r := lt_of_lt_of_le (add_pos g.base g.pos) g.rlow
    have hb : d + r/8 ≤ b := by
      have tx : 4*d ≤ 3*b := by nlinarith only [g.low,g.base,g.pos]
      linarith only [tx,show r ≤ 2*b from min_le_right _ _]
    have hx : 2*area l ≤ r*d := by
      linarith only [t,mul_le_mul_of_nonneg_right (show 3*d ≤ r from le_min mo.1 mo.2) g.pos.le]
    let s := exactStrip M n l r u b hr (min_le_left _ _) len few
      (fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩)
      (by linarith only [hx,mul_le_mul_of_nonneg_right hb hr.le])
    exact ⟨s.val.swap,s.bill⟩

def fitPick (M : Model) (n : ℕ) (l : Tiles) (L : ℝ) (eq : L = d^2)
    (g : Gap b u d) (len : l.length ≤ n) (few : Few l)
    (h : Small b u l) (m : Mode b u d l) (sel : Selected L l) :
    Job M n 4 (Plan l b u) := by
  if t : area l ≤ 3*L/2 then
    let z := gapStrip M n l g len few h m (by rwa [← eq])
    exact ⟨z.val,(Bill.scans M n 10).plus z.bill⟩
  else
    refine ⟨?_,(Bill.scans M n 10).up⟩
    match l with
    | [p] => exact Plan.one (h p (by simp)).2.2 (h p (by simp)).2.1
    | [x,y] =>
      have price : x.area < L ∧ y.area < L := by
        simp [Selected] at sel
        exact sel.resolve_right (by simpa using t)
      exact pair g h m (price.1.trans_eq eq) (price.2.trans_eq eq)
    | [] | _ :: _ :: _ :: _ => simp [Selected] at sel;exact (t sel).elim

variable {P T A : Tiles} {B D : ℝ} {F S : Tile}

structure Group (P : Tiles) (S : Tile) (T : Tiles) (F : Tile) (B D : ℝ) (n : ℕ)
    (d : ℝ) (l : Tiles) extends Trial P S T F B D n where
  gap : Gap (B-width P) S.h d
  target : ℝ
  eq : target = d^2
  less : target ≤ eta P S F B D
  saves : eta P S F B D - (S.h-F.h)*S.w ≤ target
  deep : S.h < D-F.w
  small : Small (B-width P) S.h l
  mode : Mode (B-width P) S.h d l

structure Removal (P : Tiles) (S : Tile) (T : Tiles) (B d : ℝ) where
  a : Tiles
  r : Tiles
  perm : (a ++ r).Perm (S :: T)
  enough : d^2 ≤ area a
  small : Small (B-width P) S.h a
  fit : Plan a (B-width P) S.h

def removeGroup (g : Grid M n) (i : Group P S T F B D n d l)
    (perm : (l ++ r).Perm (S :: T)) (enough : i.target ≤ area l) :
    Job M n 5 (Removal P S T B d) := by
  let m := parts l fun p => ε < p.w
  have hperm := (m.perm.append_right r).trans perm
  have len₀ := hperm.length_eq
  simp only [List.length_append,List.length_cons] at len₀
  have len := i.toTrial.size
  have ha := area_perm hperm
  rw [area_append,area_append,area_cons] at ha
  have few := count_solid m.good (fun p hp => (i.small p (m.yes_mem _ hp)).1)
    (by linarith only [ha,i.budget,area_nn m.no,area_nn r,area_nn P])
  let b := Bill.scans M n 40
  if h : i.target ≤ area m.yes then
    let k := pick m.yes i.target (by rw [i.eq];exact sq_pos_of_pos i.gap.pos) h
    have sub : ∀ p ∈ k.a, p ∈ l :=
      fun p hp => m.yes_mem _ (k.perm.mem_iff.mp (List.mem_append_left _ hp))
    have small := i.small.sub sub
    have z := k.perm.length_eq
    rw [List.length_append] at z
    let t := fitPick M n k.a i.target i.eq i.gap (by omega) (by unfold Few at *;omega)
      small (i.mode.sub sub) k.price
    refine ⟨⟨k.a,k.r ++ m.no ++ r,?_,i.eq.ge.trans k.enough,small,t.val⟩,b.plus t.bill⟩
    have ht := ((k.perm.append_right m.no).append_right r).trans hperm
    simpa only [List.append_assoc] using ht
  else
    let x := fillTo m.no (i.target-area m.yes) (by linarith)
    have h₀ := area_perm m.perm
    rw [area_append] at h₀
    have lo := x.enough (by linarith)
    have hi := x.price ε eps_pos.le (fun p hp => by
      have hh := (i.small _ (m.no_mem _ hp)).2.1
      exact (mul_le_of_le_one_right p.wn (hh.trans i.side)).trans (le_of_not_gt (m.bad _ hp)))
    have front : (m.yes ++ x.used ++ x.rest).Perm l := by
      rw [List.append_assoc]
      exact ((List.Perm.of_eq x.eq.symm).append_left _).trans m.perm
    have sub := i.small.sub (a := m.yes ++ x.used)
      (fun p hp => front.mem_iff.mp (List.mem_append_left _ hp))
    have pf := (front.append_right r).trans perm
    rw [List.append_assoc (m.yes ++ x.used)] at pf
    let t := Trial.gapPlan g i.toTrial pf sub (by
      rw [area_append];linarith only [hi,i.less,eps_pos])
    exact ⟨⟨_,_,pf,by rw [area_append,← i.eq];linarith only [lo],sub,t.val⟩,(b.plus t.bill).up⟩

end Universal.Alg
