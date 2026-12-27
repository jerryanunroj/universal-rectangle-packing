import Universal.Gap
import Universal.Turn

/-! # The standing row and the first shelf test

We work under the assumption that the list cannot be packed. Hence
every proposed packing either has a failed shelf or is a contradiction.
The flat leader is selected independently of the overflow. -/

noncomputable section
namespace Universal

structure Start (P : Tiles) (S : Tile) (T : Tiles) : Prop where
  row : ∀ p ∈ P, S.h ≤ p.h ∧ p.h ≤ 1
  ordered : ∀ p ∈ P, p.w ≤ p.h
  tail : ∀ p ∈ S :: T, p.w ≤ p.h ∧ p.h ≤ S.h
  side : S.h ≤ 1
  budget : area P + S.area + area T ≤ 1
  pw : width P ≤ W
  cross : W < width P + S.w

structure Bad (P : Tiles) (S : Tile) (T : Tiles) : Prop extends Start P S T where
  no : ¬ Fits (P ++ S :: T) W H

structure Leader (S : Tile) (T : Tiles) (F : Tile) : Prop where
  mem : F ∈ S :: T
  top : ∀ p ∈ S :: T, p.w ≤ F.w

def gap (P : Tiles) := W - width P
def eta (P : Tiles) (S F : Tile) (B D : ℝ) :=
  1 - width P*S.h - F.h*F.w - (B-S.h)*(D-F.w-S.h)

inductive Base : ℝ → ℝ → Prop
  | short : Base H W
  | long : Base W H

variable {P T a r l : Tiles} {S F : Tile} {B D : ℝ}

theorem Base.bounds (base : Base B D) : H ≤ B ∧ B ≤ W ∧ H ≤ D ∧ D ≤ W := by
  cases base <;> exact ⟨by linarith only [HW],by linarith only [HW],
    by linarith only [HW],by linarith only [HW]⟩

theorem find_leader (S : Tile) (T : Tiles) : ∃ F, Leader S T F := by
  obtain ⟨l,h,order⟩ := sorted Tile.w (S :: T)
  cases l with
  | nil => simp at h
  | cons p l =>
    refine ⟨p,h.mem_iff.mp (by simp),fun q hq => ?_⟩
    rcases List.mem_cons.mp (h.mem_iff.mpr hq) with rfl|hp
    · exact le_rfl
    exact (List.pairwise_cons.mp order).1 _ hp

theorem begin_row (l : Tiles) (val : ∀ t ∈ l, t.valid) (total : area l ≤ 1)
    (bad : ¬ Fits l W H) : ∃ P S T, Bad P S T := by
  obtain ⟨a,perm,order⟩ := sorted Tile.h l
  have hh : ∀ t ∈ a, t.valid := fun p hp => val p (perm.mem_iff.mp hp)
  have ho : W < width a := by
    by_contra! h
    exact bad ((Fits.row h (fun p hp => (hh p hp).2.trans Hgt.le)).perm perm)
  obtain ⟨P,S,T,rfl,hp,hs⟩ := cross_width a Wpos.le ho
  have h : area P + S.area + area T ≤ 1 := by
    rw [← area_perm perm,area_append,area_cons] at total
    linarith only [total]
  obtain ⟨_,ht,hsep⟩ := List.pairwise_append.mp order
  simp only [List.forall_mem_append,List.forall_mem_cons] at hh
  refine ⟨P,S,T,⟨⟨?_,fun p h => (hh.1 p h).1,?_,hh.2.1.2,h,hp,hs⟩,fun f => bad (f.perm perm)⟩⟩
  · exact fun p hx => ⟨hsep p hx S (by simp),(hh.1 p hx).2⟩
  · exact List.forall_mem_cons.mpr ⟨⟨hh.2.1.1,le_rfl⟩,
      fun p hx => ⟨(hh.2.2 p hx).1,(List.pairwise_cons.mp ht).1 p hx⟩⟩

namespace Start
variable (i : Start P S T)
include i

theorem su : S.w ≤ S.h := (i.tail S (by simp)).1
theorem gn : 0 ≤ gap P := sub_nonneg.mpr i.pw
theorem gs : gap P < S.w := by unfold gap; linarith only [i.cross]
theorem gu : gap P < S.h := i.gs.trans_le i.su
theorem pa : area P = width P * S.h + excess P S.h :=
  area_eq fun p hp => (i.row p hp).1

theorem reserve : W*S.h + excess P S.h + area T < 1 := by
  have h := i.budget
  rw [i.pa,Tile.area] at h
  linarith only [h,mul_lt_mul_of_pos_right i.cross S.hp]

theorem wu : W*S.h < 1 := by linarith only [i.reserve,excess_nn P S.h,area_nn T]
theorem half : S.h < W/2 := by
  apply lt_of_mul_lt_mul_left _ Wpos.le
  linarith only [i.wu,Wsq]
theorem uh : S.h < H := i.side.trans_lt Hgt
theorem hbound (base : Base B D) : ∀ p ∈ P, p.h ≤ D :=
  fun p hp => (i.row p hp).2.trans (Hgt.le.trans base.bounds.2.2.1)
theorem lb (f : Leader S T F) :
    gap P < S.w ∧ S.w ≤ F.w ∧ F.w ≤ F.h ∧ F.h ≤ S.h :=
  ⟨i.gs,f.top S (by simp),i.tail F f.mem⟩

theorem small {A : Tiles} (hA : ∀ t ∈ A, t ∈ S :: T)
    (hs : ∀ t ∈ A, t.w ≤ B - width P) : Small (B-width P) S.h A :=
  fun p hp => ⟨(i.tail _ (hA _ hp)).1,(i.tail _ (hA _ hp)).2,hs p hp⟩

theorem saving (f : Leader S T F) (hz : S.h < D-F.w)
    (perm : (a ++ F :: r).Perm (S :: T)) (hs : S ∈ F :: r)
    (fail : Crash P B S.h (D-F.w) F.h (flat r)) :
    area a + excess P (D-F.w) < eta P S F B D - (S.h-F.h)*S.w := by
  have h := shelf_refined (D := D) (p := F.turn) (s := S.w) fail
    (i.tail _ f.mem).2 hz (fun p hmem => (i.row _ hmem).1)
    ⟨S.turn,show S.turn ∈ flat (F :: r) from mem_flat.mpr hs,rfl,rfl⟩
  have ha := area_perm perm
  simp only [area_append,area_cons,area_flat,Tile.turn_w,Tile.turn_h,Tile.turn_area] at h ha
  unfold eta
  linarith only [i.budget,h,ha]

end Start

namespace Bad
variable (i : Bad P S T)
include i

theorem reject (h : Fits l W H) (eq : bag l = bag (P ++ S :: T)) : False :=
  i.no (h.congr eq)

theorem reject' (h : Fits l H W) (eq : bag l = bag (P ++ S :: T)) : False :=
  i.reject h.swap eq

theorem rejectBase (base : Base B D) (h : Fits l B D)
    (eq : bag l = bag (P ++ S :: T)) : False := by
  cases base
  · exact i.reject' h eq
  · exact i.reject h eq

theorem fail (base : Base B D) (hp : width P ≤ B)
    (hg : Fits a (B-width P) S.h) (ord : Desc Tile.h (F :: r))
    (sm : ∀ p ∈ r, p.w ≤ S.h) (eq : bag (a ++ F :: r) = bag (S :: T)) :
    Crash P B S.h (D-F.h) F.w r := by
  rcases shelves P B D S.h F r ord sm with h|h
  · have g := assemble hp (i.hbound base) S.hn (i.uh.le.trans base.bounds.2.2.1) hg h
    exact (i.rejectBase base g (by rw [List.append_assoc,bag_append,eq,bag_append])).elim
  exact h

/-- Repeating the flat test preserves both the overflow and the
leader. No tie-breaking condition on the remaining pieces is needed. -/
theorem rerun (f : Leader S T F) (base : Base B D) (hp : width P ≤ B)
    (perm : (a ++ l).Perm (S :: T)) (sm : ∀ p ∈ a, p.w ≤ B-width P)
    (hg : Fits a (B-width P) S.h) :
    ∃ r : Tiles, (F :: r).Perm l ∧ S ∈ F :: r ∧ Desc Tile.w (F :: r) ∧
      Crash P B S.h (D-F.w) F.h (flat r) := by
  have stay : ∀ t ∈ S :: T, S.w ≤ t.w → t ∈ l := by
    intro t ht hs
    rcases List.mem_append.mp (perm.mem_iff.mpr ht) with ha|ha
    · exfalso
      linarith only [i.cross,sm _ ha,base.bounds.2.1,hs]
    exact ha
  obtain ⟨k,m,rfl⟩ := List.mem_iff_append.mp (stay _ f.mem (f.top S (by simp)))
  obtain ⟨r,h,order⟩ := sorted Tile.w (k ++ m)
  have pf : (F :: r).Perm (k ++ F :: m) := (h.cons F).trans List.perm_middle.symm
  have hr : ∀ p ∈ r, p ∈ S :: T :=
    fun p hmem => perm.mem_iff.mp (List.mem_append_right _ (pf.mem_iff.mp (.tail _ hmem)))
  have first := fun t hmem => f.top t (hr t hmem)
  have ho : Desc Tile.w (F :: r) := List.pairwise_cons.mpr ⟨first,order⟩
  refine ⟨r,pf,pf.mem_iff.mpr (stay S (by simp) le_rfl),ho,?_⟩
  apply i.fail (F := F.turn) base hp hg
  · change Desc Tile.h (flat (F :: r))
    exact List.pairwise_map.mpr ho
  · exact fun t ht => (i.tail _ (hr _ (mem_flat.mp ht))).2
  · rw [bag_append,← flat_cons,bag_flat,bag_perm pf,← bag_append,bag_perm perm]

theorem test (f : Leader S T F) (base : Base B D) (hp : width P ≤ B) :
    ∃ r : Tiles, (F :: r).Perm (S :: T) ∧ S ∈ F :: r ∧ Desc Tile.w (F :: r) ∧
      Crash P B S.h (D-F.w) F.h (flat r) :=
  i.rerun (a := []) f base hp (List.Perm.refl _) (by simp) Fits.nil

theorem initial_eta (f : Leader S T F) (base : Base B D) (hp : width P ≤ B) :
    0 < eta P S F B D := by
  obtain ⟨r,perm,_,_,h⟩ := i.test f base hp
  have g := shelf_bound (p := F.turn) (D := D) h (i.tail _ f.mem).2
    (i.uh.trans_le base.bounds.1) (fun p hmem => (i.row _ hmem).1)
  have ha := area_perm perm
  simp only [area_cons,area_flat,Tile.turn_w,Tile.turn_h,Tile.turn_area] at g ha
  unfold eta
  linarith only [i.budget,g,ha]

theorem below (f : Leader S T F) (base : Base B D) (hp : width P ≤ B)
    (hz : S.h < D-F.w) (perm : (a ++ l).Perm (S :: T))
    (sm : ∀ p ∈ a, p.w ≤ B-width P) (hg : Fits a (B-width P) S.h) :
    area a < eta P S F B D - (S.h-F.h)*S.w := by
  obtain ⟨r,pr,hs,_,fail⟩ := i.rerun f base hp perm sm hg
  have g := i.saving f hz ((pr.append_left a).trans perm) hs fail
  linarith only [g,excess_nn P (D-F.w)]

theorem too_small {d : ℝ} (f : Leader S T F) (base : Base B D) (hp : width P ≤ B)
    (hz : S.h < D-F.w) (target : eta P S F B D - (S.h-F.h)*S.w ≤ d^2)
    (g : Gap (B-width P) S.h d) (perm : (a ++ l).Perm (S :: T))
    (sm : Small (B-width P) S.h a) (mode : Mode (B-width P) S.h d a) :
    area a < d^2 := by
  by_contra! h
  obtain ⟨x,y,p,ha,hx⟩ := g.choose sm mode h
  have t := (p.append_right l).trans perm
  rw [List.append_assoc] at t
  exact not_lt.mpr (target.trans ha) (i.below f base hp hz t
    (fun q hq => (sm q (p.mem_iff.mp (List.mem_append_left _ hq))).2.2) hx)

end Bad
end Universal
