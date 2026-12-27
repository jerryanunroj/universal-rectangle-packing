import Universal.Basic
import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # Finite lists of pieces

A tile has ordered sides. In the input list we usually put the short
side first. A bag forgets orientation and order but keeps labels and multiplicities.
In particular equal squares are charged and placed separately. -/

noncomputable section
namespace Universal

structure Tile where
  w : ℝ
  h : ℝ
  wp : 0 < w
  hp : 0 < h
  label : ℕ

abbrev Tiles := List Tile

namespace Tile
def turn (p : Tile) : Tile := ⟨p.h, p.w, p.hp, p.wp, p.label⟩
def shape (p : Tile) := ((min p.w p.h, max p.w p.h),p.label)
def area (p : Tile) := p.w * p.h
def valid (p : Tile) := p.w ≤ p.h ∧ p.h ≤ 1

variable (p : Tile)
@[simp] theorem turn_w : p.turn.w = p.h := rfl
@[simp] theorem turn_h : p.turn.h = p.w := rfl
@[simp] theorem turn_turn : p.turn.turn = p := rfl
@[simp] theorem turn_label : p.turn.label = p.label := rfl
@[simp] theorem turn_shape : p.turn.shape = p.shape := by
  simp only [shape, turn_w, turn_h, turn_label, min_comm p.h, max_comm p.h]
@[simp] theorem turn_area : p.turn.area = p.area := mul_comm _ _
theorem ap : 0 < p.area := mul_pos p.wp p.hp
theorem wn : 0 ≤ p.w := p.wp.le
theorem hn : 0 ≤ p.h := p.hp.le
end Tile

def bag (l : Tiles) : Multiset ((ℝ × ℝ) × ℕ) := ↑(l.map Tile.shape)
def flat (l : Tiles) : Tiles := l.map Tile.turn

def mass (f : Tile → ℝ) (l : Tiles) : ℝ := (l.map f).sum
def area := mass Tile.area
def width := mass Tile.w
def height := mass Tile.h

variable {p : Tile} {l k m : Tiles} {f g : Tile → ℝ}

@[simp] theorem bag_nil : bag [] = 0 := rfl
@[simp] theorem bag_cons : bag (p :: l) = {p.shape} + bag l := by
  simp [bag]
@[simp] theorem bag_append : bag (l ++ k) = bag l + bag k := by simp [bag]
@[simp] theorem bag_flat : bag (flat l) = bag l := by simp [bag, flat, Function.comp_def]
theorem bag_single_turn : bag [p.turn] = bag [p] := by simp [bag]
theorem bag_perm (h : l.Perm k) : bag l = bag k := Multiset.coe_eq_coe.mpr (h.map _)

@[simp] theorem flat_nil : flat [] = [] := rfl
@[simp] theorem flat_cons : flat (p :: l) = p.turn :: flat l := rfl
@[simp] theorem flat_append : flat (l ++ k) = flat l ++ flat k := List.map_append
@[simp] theorem flat_flat : flat (flat l) = l := by simp [flat, Function.comp_def]
@[simp] theorem mem_flat : p ∈ flat l ↔ p.turn ∈ l := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact hx
  · intro h
    exact List.mem_map.mpr ⟨p.turn,h,rfl⟩

@[simp] theorem mass_nil : mass f [] = 0 := rfl
@[simp] theorem mass_cons : mass f (p :: l) = f p + mass f l := List.sum_cons
@[simp] theorem mass_append : mass f (l ++ k) = mass f l + mass f k := by simp [mass]
theorem mass_perm (h : l.Perm k) : mass f l = mass f k := (h.map f).sum_eq

theorem mass_nonneg (h : ∀ p ∈ l, 0 ≤ f p) : 0 ≤ mass f l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [mass_cons]
    exact add_nonneg (h p (by simp)) (ih fun t ht => h t (.tail _ ht))

theorem mass_mono (h : ∀ p ∈ l, f p ≤ g p) : mass f l ≤ mass g l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [mass_cons, mass_cons]
    exact add_le_add (h p (by simp)) (ih fun t ht => h t (.tail _ ht))

theorem mass_congr (h : ∀ p ∈ l, f p = g p) : mass f l = mass g l := by
  apply le_antisymm
  · exact mass_mono fun t ht => (h t ht).le
  · exact mass_mono fun t ht => (h t ht).ge

theorem mass_scale (c : ℝ) (l : Tiles) (f : Tile → ℝ) :
    mass (fun p => c * f p) l = c * mass f l := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [mass_cons, ih, mul_add]

theorem mass_add (f g : Tile → ℝ) (l : Tiles) :
    mass (fun p => f p + g p) l = mass f l + mass g l := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [mass_cons, ih]; ring

theorem le_mass (hp : p ∈ l) (h : ∀ q ∈ l, 0 ≤ f q) : f p ≤ mass f l := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hp
  simp only [List.forall_mem_append, List.forall_mem_cons] at h
  rw [mass_append, mass_cons]
  linarith only [mass_nonneg h.1, mass_nonneg h.2.2]

@[simp] theorem area_nil : area [] = 0 := rfl
@[simp] theorem area_cons : area (p :: l) = p.area + area l := mass_cons
@[simp] theorem area_append : area (l ++ k) = area l + area k := mass_append
@[simp] theorem area_flat : area (flat l) = area l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]
theorem area_perm (h : l.Perm k) : area l = area k := mass_perm h
theorem area_nn (l : Tiles) : 0 ≤ area l := mass_nonneg fun p _ => p.ap.le
theorem le_area (hp : p ∈ l) : p.area ≤ area l := le_mass hp fun q _ => q.ap.le

@[simp] theorem width_nil : width [] = 0 := rfl
@[simp] theorem width_cons : width (p :: l) = p.w + width l := mass_cons
@[simp] theorem width_append : width (l ++ k) = width l + width k := mass_append
theorem width_perm (h : l.Perm k) : width l = width k := mass_perm h
theorem width_nn (l : Tiles) : 0 ≤ width l := mass_nonneg fun p _ => p.wn
theorem le_width (hp : p ∈ l) : p.w ≤ width l := le_mass hp fun q _ => q.wn
@[simp] theorem height_nil : height [] = 0 := rfl
@[simp] theorem height_cons : height (p :: l) = p.h + height l := mass_cons
@[simp] theorem height_append : height (l ++ k) = height l + height k := mass_append
theorem height_perm (h : l.Perm k) : height l = height k := mass_perm h
theorem height_nn (l : Tiles) : 0 ≤ height l := mass_nonneg fun p _ => p.hn
theorem le_height (hp : p ∈ l) : p.h ≤ height l := le_mass hp fun q _ => q.hn
@[simp] theorem width_flat : width (flat l) = height l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]
@[simp] theorem height_flat : height (flat l) = width l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]

theorem floor_area {s : ℝ} (h : ∀ p ∈ l, s ≤ p.h) : width l * s ≤ area l := by
  rw [mul_comm, width, ← mass_scale]
  exact mass_mono fun p hp => by
    change s * p.w ≤ p.w * p.h
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h p hp) p.wn

theorem floor_area_strict {s : ℝ} (h0 : l ≠ []) (h : ∀ p ∈ l, s < p.h) :
    width l * s < area l := by
  obtain ⟨p,l,rfl⟩ := List.exists_cons_of_ne_nil h0
  rw [width_cons, area_cons, add_mul]
  simp only [List.forall_mem_cons] at h
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h.1 p.wp)
    (floor_area fun q hq => (h.2 q hq).le)

theorem split (f : Tile → Prop) (l : Tiles) :
    ∃ a b : Tiles, (a ++ b).Perm l ∧ (∀ p ∈ a, f p) ∧ (∀ p ∈ b, ¬ f p) := by
  classical
  refine ⟨_,_,List.filter_append_perm (fun p => decide (f p)) l, ?_, ?_⟩ <;>
    simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] <;>
    exact fun p hp => hp.2

def Desc (f : Tile → ℝ) (l : Tiles) := l.Pairwise fun a b => f b ≤ f a

theorem sorted (f : Tile → ℝ) (l : Tiles) : ∃ a : Tiles, a.Perm l ∧ Desc f a := by
  let le := fun a b => decide (f b ≤ f a)
  refine ⟨_, List.mergeSort_perm l le, ?_⟩
  have h : ∀ x y z, le x y = true → le y z = true → le x z = true := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ h₁ h₂ => h₂.trans h₁
  have ht : ∀ x y, (le x y || le y x) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  simpa only [Desc, le, decide_eq_true_eq] using List.pairwise_mergeSort h ht l

end Universal
