import Universal.Buckets

/-! # Sorting the padded records

A shelf keeps the exact widths. In a strip only, a width may grow to
match the new height. The bucket identifier is assigned before capping. -/

noncomputable section
namespace Universal.Alg

variable {M : Model} {n : ℕ} {c : ℝ} {l : Tiles} {s : Items} {wide : Bool}

def Size (c : ℝ) (wide : Bool) (p : Tile) := p.w ≤ 1 ∧ p.h ≤ c ∧ (wide = true → p.h ≤ p.w)
def Rule (M : Model) (n : ℕ) (c : ℝ) (wide : Bool) (i : Item) :=
  Fair M n i ∧ i.q.h ≤ c ∧ i.q.w = if wide then max i.p.w i.q.h else i.p.w

structure Tag (M : Model) (n : ℕ) (c : ℝ) (wide : Bool) where
  id : Fin (slots M n)
  item : Item
  rule : Rule M n c wide item
  spec : item.q.h = min c (point M n id.val)
  probes : ℕ
  bound : probes ≤ 18*rate M n

def tag (g : Grid M n) (wide : Bool) (c : ℝ) (hc : c ≤ 1) (p : Tile) (hp : Size c wide p) :
    {z : Tag M n c wide // z.item.p = p} := by
  let t := locate g p.h p.hp (hp.2.1.trans hc)
  let y := min c t.val
  let x := if wide then max p.w y else p.w
  have h : p.h ≤ y := le_min hp.2.1 t.up
  have h' : y ≤ c := min_le_left _ _
  have w : p.w ≤ x := by unfold x;split;exacts [le_max_left _ _,le_rfl]
  have w' : x ≤ 1 := by unfold x;split;exacts [max_le hp.1 (h'.trans hc),hp.1]
  have he : y ≤ p.h + error M n p.h := (min_le_right _ _).trans t.extra
  have we : x ≤ p.w + error M n p.w := by
    unfold x
    split
    · rename_i yes
      exact max_extra M n p.wn (hp.2.2 yes) he
    exact le_add_of_nonneg_right (error_nn _ _ p.wn)
  let q : Tile := ⟨x,y,p.wp.trans_le w,p.hp.trans_le h,p.label⟩
  exact ⟨⟨⟨t.i,t.valid⟩,⟨p,q,w,h⟩,⟨⟨w',h'.trans hc,we,he⟩,h',rfl⟩,
    congrArg (min c) t.spec,t.probes,t.bound⟩,rfl⟩

abbrev Tags (M : Model) (n : ℕ) (c : ℝ) (wide : Bool) := List (Tag M n c wide)
def entries (a : Tags M n c wide) : Items := a.map Tag.item
def probes (a : Tags M n c wide) : ℕ := (a.map Tag.probes).sum

def markList (g : Grid M n) (wide : Bool) (c : ℝ) (hc : c ≤ 1)
    (l : Tiles) (hl : ∀ p ∈ l, Size c wide p) :
    {a : Tags M n c wide // raw (entries a) = l} := by
  match l with
  | [] => exact ⟨[],rfl⟩
  | p :: r =>
    have hv := List.forall_mem_cons.mp hl
    let i := tag g wide c hc p hv.1
    let k := markList g wide c hc r hv.2
    refine ⟨i.val :: k.val,?_⟩
    change i.val.item.p :: raw (entries k.val) = _
    rw [i.property,k.property]

theorem probes_le (a : Tags M n c wide) : probes a ≤ 18 * rate M n * a.length := by
  induction a with
  | nil => simp [probes]
  | cons i a ih =>
    change i.probes + probes a ≤ _
    rw [List.length_cons,Nat.mul_succ]
    have := i.bound
    omega

structure Batch (M : Model) (n : ℕ) (c : ℝ) (wide : Bool) (l : Tiles) where
  data : Items
  perm : (raw data).Perm l
  order : Desc Tile.h (pads data)
  rule : ∀ i ∈ data, Rule M n c wide i
  ticks : ℕ
  storage : ticks ≤ 1000*(slots M n + l.length)
  tests : ℕ
  comparisons : tests ≤ 18 * rate M n * l.length

def batch (g : Grid M n) (wide : Bool) (c : ℝ) (hc : c ≤ 1)
    (l : Tiles) (hl : ∀ p ∈ l, Size c wide p) : Batch M n c wide l := by
  let a := markList g wide c hc l hl
  let t := bucketSort Tag.id a.val
  have len : a.val.length = l.length := by
    have hh := congrArg List.length a.property
    simpa [raw,entries] using hh
  refine ⟨entries t.data,?_,?_,?_,100*(a.val.length + t.visits),?_,probes a.val,
    (probes_le _).trans (by rw [len])⟩
  · exact ((t.perm.map Tag.item).map Item.p).trans (List.Perm.of_eq a.property)
  · apply List.pairwise_map.mpr
    apply List.pairwise_map.mpr
    apply t.order.imp
    intro i j h
    rw [i.spec,j.spec]
    exact min_le_min le_rfl (point_mono M n h)
  · intro i hi
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hi
    exact p.rule
  · have := t.bound
    omega

namespace Batch
variable (a : Batch M n c wide l)
include a

theorem length_eq : a.data.length = l.length := by simpa using a.perm.length_eq
theorem fair : ∀ i ∈ a.data, Fair M n i := fun i hi => (a.rule i hi).1
theorem cap : ∀ p ∈ pads a.data, p.h ≤ c := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact (a.rule i hi).2.1

theorem origins {P : Tile → Prop} (h : ∀ p ∈ l, P p) :
    ∀ i ∈ a.data, P i.p := fun i hi => h _ (a.perm.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem thickness (h : wide = true) (hw : ∀ p ∈ l, p.w ≤ c) :
    ∀ p ∈ pads a.data, p.h ≤ p.w ∧ p.w ≤ c := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  rw [(a.rule i hi).2.2,ite_eq_left h]
  exact ⟨le_max_right _ _,max_le (a.origins hw i hi) (a.rule i hi).2.1⟩

theorem widths (h : wide = false) : ∀ i ∈ a.data, i.q.w = i.p.w := by
  intro i hi
  rw [(a.rule i hi).2.2,h]
  rfl

theorem area (hn : 0 < n) (len : l.length ≤ n) (ha : Universal.area l ≤ 1) :
    Universal.area (pads a.data) ≤ Universal.area l + ε := by
  have e := area_perm a.perm
  rw [← e] at ha ⊢
  exact round_budget hn a.fair (a.length_eq.trans_le len) ha

end Batch
end Universal.Alg
