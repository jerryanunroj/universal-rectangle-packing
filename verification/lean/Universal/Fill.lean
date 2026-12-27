import Universal.FlatJob
import Universal.Halves

/-! # Filling to a target or exhausting the supply -/

noncomputable section
namespace Universal.Alg

structure Fill (l : Tiles) (z : ℝ) where
  used : Tiles
  rest : Tiles
  eq : l = used ++ rest
  stop : area used < z → rest = []
  price : ∀ x : ℝ, 0 ≤ x → (∀ t ∈ l, t.area ≤ x) → area used ≤ z+x

def fillTo (l : Tiles) (z : ℝ) (h : 0 ≤ z) : Fill l z := by
  match l with
  | [] => exact ⟨[],[],rfl,fun _ => rfl,fun _ hx _ => add_nonneg h hx⟩
  | p :: l =>
    if t : z ≤ p.area then
      refine ⟨[p],l,rfl,?_,?_⟩
      · simp [not_lt.mpr t]
      · intro x _ hx;rw [area_cons,area_nil];linarith only [h,hx p (by simp)]
    else
      let r := fillTo l (z-p.area) (by linarith)
      refine ⟨p :: r.used,r.rest,congrArg (List.cons p) r.eq,?_,?_⟩
      · intro g
        rw [area_cons] at g
        exact r.stop (by linarith)
      · intro x hx ht
        rw [area_cons]
        linarith only [r.price _ hx (fun q hq => ht _ (.tail _ hq))]

variable {P T R A l r a t : Tiles} {S F p : Tile} {B D u : ℝ} {M : Model} {n : ℕ}

theorem Fill.enough {d : ℝ} (x : Fill l d) (h : d ≤ area l) : d ≤ area x.used := by
  by_contra! bad
  have he := x.eq
  rw [x.stop bad,List.append_nil] at he
  rw [he] at h
  linarith

def pull (p : Tile) (l : Tiles) (h : p ∈ l) : {r : Tiles // (p :: r).Perm l} := by
  match l with
  | [] => simp at h
  | q :: l =>
    if e : p.w = q.w ∧ p.h = q.h ∧ p.label = q.label then
      have he : p = q := by cases p;cases q;simp at *;tauto
      exact ⟨l,by rw [he]⟩
    else
      let t := pull p l ((List.mem_cons.mp h).resolve_left fun a => e (by rw [a];simp))
      exact ⟨q :: t.val,(List.Perm.swap _ _ _).trans (t.property.cons q)⟩

namespace Trial

variable (i : Trial P S T F B D n)
include i

theorem stay (perm : (a ++ l).Perm (S :: T)) (sm : Small (B-width P) S.h a) : F ∈ l := by
  rcases List.mem_append.mp (perm.mem_iff.mpr i.lead.mem) with h|h
  · linarith only [i.cross,i.lead.top S (by simp),(sm F h).2.2,i.base.bounds.2.1]
  exact h

def gapPlan (g : Grid M n) (i : Trial P S T F B D n)
    (perm : (a ++ l).Perm (S :: T)) (sm : Small (B-width P) S.h a)
    (h : area a ≤ eta P S F B D + 2*ε) :
    Job M n 3 (Plan a (B-width P) S.h) := by
  have len := perm.length_eq
  rw [List.length_append,List.length_cons] at len
  have he := area_perm perm
  rw [area_append,area_cons] at he
  have hl : a.length ≤ n := by have := i.size;omega
  have price : area a ≤ 1 := by linarith only [i.budget,he,area_nn l,area_nn P]
  have strip := roundStrip g a S.h (B-width P) S.hp i.side hl price
    (fun p hp => ⟨(sm _ hp).1,(sm _ hp).2.1⟩) (by
      rw [ε] at h ⊢;linarith only [h,i.margin])
  exact ⟨strip.val.swap,strip.bill⟩

def tryFlat (g : Grid M n) (i : Trial P S T F B D n)
    (perm : (a ++ l).Perm (S :: T)) (sm : Small (B-width P) S.h a)
    (bottom : Plan a (B-width P) S.h) :
    Job M n 8 (Verdict (Answer P S T) (Failure P S T F B D a)) := by
  let e := eta P S F B D + ε
  let f := pull F l (i.stay perm sm)
  have h := (f.property.append_left a).trans perm
  let cost := Bill.scans M n 50
  if ha : e ≤ area a then
    let w := roundFlat g i h bottom ha
    exact ⟨.yes w.val,(cost.plus w.bill).up⟩
  else
    have pos : 0 < e := lt_of_le_of_lt (area_nn _) (lt_of_not_ge ha)
    have b := i.gap_small pos
    let m := parts f.val fun p => p.w ≤ ε
    let x := fillTo m.yes (e-area a) (by linarith)
    have t : (x.used ++ (x.rest ++ m.no)).Perm f.val := by
      have he := congrArg (· ++ m.no) x.eq
      rw [List.append_assoc] at he
      exact (List.Perm.of_eq he.symm).trans m.perm
    have left := ((t.cons F).append_left a).trans h
    have all : (a ++ x.used ++ F :: (x.rest ++ m.no)).Perm (S :: T) := by
      rw [List.append_assoc]
      exact (List.perm_middle.append_left a).trans left
    have inY : ∀ p ∈ x.used, p ∈ m.yes := fun p hp => by
      have he := List.mem_append_left x.rest hp; exact x.eq.symm ▸ he
    have thin : ∀ p ∈ x.used, Thin p := fun p hp => m.good _ (inY p hp)
    have small : Small (B-width P) S.h (a ++ x.used) := by
      unfold Small
      rw [List.forall_mem_append]
      refine ⟨sm,fun p hp => ?_⟩
      have hh := i.rest h p (m.yes_mem _ (inY p hp))
      exact ⟨hh.1,hh.2.1,(thin p hp).trans b.le⟩
    have price : area (a ++ x.used) ≤ eta P S F B D + 2*ε := by
      have ht := x.price ε eps_pos.le fun p hp => by
        have ht := i.rest h p (m.yes_mem p hp)
        exact (mul_le_of_le_one_right p.wn (ht.2.1.trans i.side)).trans (m.good p hp)
      rw [area_append]
      unfold e at ht
      linarith only [ht]
    let z := gapPlan g i all small price
    if done : e ≤ area (a ++ x.used) then
      let w := roundFlat g i all z.val done
      exact ⟨.yes w.val,(cost.plus z.bill).plus w.bill⟩
    else
      rw [area_append] at done
      have empty := x.stop (by linarith)
      rw [empty,List.nil_append] at all
      let w := solidFlat M i all small z.val (fun p hp => lt_of_not_ge (m.bad p hp)) thin
      exact ⟨w.val,(cost.plus z.bill).plus w.bill⟩

end Trial
end Universal.Alg
