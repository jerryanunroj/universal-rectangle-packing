import Universal.RAM.Fold

/-! # Basic scans used in the packing -/

noncomputable section
namespace Universal.RAM
open Alg
variable {I A B D X J : Type} {c : Ctx I A} {s : I → List B} {r : I → List D}
    {x : I → D} {y : I → X} {l : I → Tiles} {a : I → Tile} {t : I → ℝ}

theorem Size.map (h : Size c s) (f : I → B → D) : Size c fun i => (s i).map (f i) :=
  h.le fun _ => (List.length_map _).le

theorem Size.filter (h : Size c s) (f : I → B → Bool) : Size c fun i => (s i).filter (f i) :=
  h.le fun _ => List.length_filter_le _ _

theorem Size.cons (h : Size c s) (f : I → B) : Size c fun i => f i :: s i :=
  h.len.inc

theorem Size.cat {t : I → List B} (h : Size c s) (b : Size c t) : Size c fun i => s i ++ t i :=
  (h.len.add b.len).le fun _ => List.length_append.le

theorem Size.tail (h : Size c s) : Size c fun i => (s i).tail :=
  h.le fun _ => by simp

theorem Size.flat (h : Size c l) : Size c fun i => Universal.flat (l i) :=
  h.map (fun _ => Tile.turn)

theorem Ctx.nil_size (c : Ctx I A) : Size c (fun _ => ([] : List B)) := c.const 0

theorem Ctx.one_size (c : Ctx I A) (x : I → B) : Size c (fun i => [x i]) := c.const 1

/-- Compute the median index by additions, without an integer division
instruction. After k pieces the two counters are the lower and upper
roundings of k/2. -/
def toggle (v : ℕ × ℕ) := (v.2,v.1 + 1)

theorem toggle_len (r : List B) :
    r.foldr (fun _ => toggle) (0,0) = (r.length/2,(r.length+1)/2) := by
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [List.foldr_cons,ih,List.length_cons]
    simp only [toggle,Prod.mk.injEq,true_and]
    omega

theorem Has.midIndex (h : Has c s) (n : Size c s) :
    Has c fun i => (s i).length/2 := by
  let d := c.fold (fun _ => ()) s (ℕ × ℕ)
  have b := d.input.snd
  have t := c.unit.fold h n ((c.nat 0).pair (c.nat 0)) (fun _ _ => toggle)
    (b.snd.pair (b.fst.nadd (d.nat 1)))
  exact t.fst.congr fun i => congrArg Prod.fst (toggle_len _)

theorem Has.simple (h : Has c s) (n : Size c s) (f : B → X)
    (e : Has (c.each (fun _ => ()) s) fun i => f i.1.2) :
    Has c fun i => (s i).map f :=
  c.unit.map h n (fun _ => f) e

theorem Has.sum {s : I → List ℝ} (h : Has c s) (n : Size c s) :
    Has c fun i => (s i).sum := by
  let d := (c.fold (fun _ => ()) s ℝ).input
  have v := c.unit.fold h n c.zero (fun _ => (· + ·)) (d.fst.snd.add d.snd)
  exact v.congr fun i => by induction s i <;> simp_all only [List.foldr_cons,
    List.foldr_nil,List.sum_cons,List.sum_nil]

theorem Has.width (h : Has c l) (n : Size c l) : Has c fun i => Universal.width (l i) :=
  (h.simple n Tile.w (c.each _ l).input.snd.w).sum (n.map _)

theorem Has.height (h : Has c l) (n : Size c l) : Has c fun i => Universal.height (l i) :=
  (h.simple n Tile.h (c.each _ l).input.snd.h).sum (n.map _)

theorem Has.area (h : Has c l) (n : Size c l) : Has c fun i => Universal.area (l i) :=
  (h.simple n Tile.area (c.each _ l).input.snd.areaT).sum (n.map _)

theorem Has.flat (h : Has c l) (n : Size c l) : Has c fun i => Universal.flat (l i) :=
  h.simple n Tile.turn (c.each _ l).input.snd.turn

theorem Has.pad (h : Has c l) (n : Size c l) : Has c fun i => (l i).map Alg.unchanged :=
  h.simple n Alg.unchanged (c.each _ l).input.snd.unchanged

theorem Has.toRaw {s : I → Items} (h : Has c s) (n : Size c s) :
    Has c fun i => raw (s i) := h.simple n Item.p (c.each _ s).input.snd.p

theorem Has.toPads {s : I → Items} (h : Has c s) (n : Size c s) :
    Has c fun i => pads (s i) := h.simple n Item.q (c.each _ s).input.snd.q

theorem Has.block (h : Has c l) (n : Size c l) (b : Has c t) :
    Has c fun i => Universal.block (l i) (t i) := by
  let d := c.each t l
  exact (b.map h n (fun i p => if t i < p.h then p.w else 0)
    ((d.input.fst.lt d.input.snd.h).ite d.input.snd.w d.zero)).sum (n.map _)

theorem Has.over (h : Has c l) (n : Size c l) (b : Has c t) :
    Has c fun i => Universal.over (l i) (t i) := by
  let d := c.each t l
  exact (b.map h n (fun i p => if t i < p.w then p.h else 0)
    ((d.input.fst.lt d.input.snd.w).ite d.input.snd.h d.zero)).sum (n.map _)

theorem Has.excess (h : Has c l) (n : Size c l) (b : Has c t) :
    Has c fun i => Universal.excess (l i) (t i) := by
  let d := c.each t l
  exact (b.map h n (fun i p => p.w * Max.max (p.h-t i) 0)
    (d.input.snd.w.mul ((d.input.snd.h.sub d.input.fst).max d.zero))).sum (n.map _)

theorem Has.parts (h : Has c l) (n : Size c l) (b : Has c x)
    (f : I → Tile → Prop) [∀ i, DecidablePred (f i)]
    (e : Has (c.each x l) fun i => decide (f i.1.1 i.1.2)) :
    Has c fun i => ((Alg.parts (l i) (f i)).yes,(Alg.parts (l i) (f i)).no) :=
  (b.filter h n (fun i p => decide (f i p)) e).pair
    (b.filter h n (fun i p => !decide (f i p)) e.neg)

theorem Has.slice (h : Has c l) (n : Size c l) (b : Has c t) :
    Has c fun i => ((Alg.slice (l i) (t i)).a,(Alg.slice (l i) (t i)).b) :=
  h.parts n b (fun i p => t i < p.h)
    ((c.each t l).input.fst.lt (c.each t l).input.snd.h)

theorem Entry.stop {z : I → B} {d : Ctx J (D × B)} {v : J → B ⊕ A}
    {w : I → ℕ} {k : ℕ} {i : I} {u : B} (e : u = z i) (h : w i+1 ≤ k*(c.w i+1)) :
    Entry c z d v w k i (.inl u) := e.symm ▸ Entry.done h

end Universal.RAM
