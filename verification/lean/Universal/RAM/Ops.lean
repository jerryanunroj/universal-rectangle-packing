import Universal.RAM.Context

/-! # Primitive operations and composition -/

noncomputable section
namespace Universal.RAM
open Alg

variable {I A B D : Type} {c : Ctx I A}

theorem Has.fst {x : I → B × D} (a : Has c x) : Has c (fun i => (x i).1) :=
  a.op .left

theorem Has.snd {x : I → B × D} (a : Has c x) : Has c (fun i => (x i).2) :=
  a.op .right

theorem Has.inl {x : I → B} (a : Has c x) : Has c (fun i => (Sum.inl (x i) : B ⊕ D)) :=
  a.op .inl

theorem Has.inr {x : I → D} (a : Has c x) : Has c (fun i => (Sum.inr (x i) : B ⊕ D)) :=
  a.op .inr

theorem Has.tag {x : I → B ⊕ D} (a : Has c x) : Has c (fun i => (x i).isLeft) :=
  a.op .tag

theorem Has.some {x : I → B} (a : Has c x) : Has c (fun i => Option.some (x i)) :=
  a.op .some

theorem Has.isSome {x : I → Option B} (a : Has c x) : Has c (fun i => (x i).isSome) :=
  a.op .isSome

theorem Has.len {x : I → List B} (a : Has c x) : Has c (fun i => (x i).length) :=
  a.op .len

theorem Has.tail {x : I → List B} (a : Has c x) : Has c (fun i => (x i).tail) :=
  a.op .tail

theorem Has.empty {x : I → List B} (a : Has c x) : Has c (fun i => (x i).isEmpty) :=
  a.op .empty

theorem Has.neg {x : I → Bool} (a : Has c x) : Has c (fun i => !(x i)) :=
  a.op .neg

theorem Has.w {x : I → Tile} (a : Has c x) : Has c (fun i => (x i).w) :=
  a.op .w

theorem Has.h {x : I → Tile} (a : Has c x) : Has c (fun i => (x i).h) :=
  a.op .h

theorem Has.label {x : I → Tile} (a : Has c x) : Has c (fun i => (x i).label) :=
  a.op .label

theorem Has.p {x : I → Item} (a : Has c x) : Has c (fun i => (x i).p) :=
  a.op .p

theorem Has.q {x : I → Item} (a : Has c x) : Has c (fun i => (x i).q) :=
  a.op .q

theorem Has.x {x : I → Place} (a : Has c x) : Has c (fun i => (x i).x) :=
  a.op .x

theorem Has.y {x : I → Place} (a : Has c x) : Has c (fun i => (x i).y) :=
  a.op .y

theorem Has.toTile {x : I → Place} (a : Has c x) : Has c (fun i => (x i).toTile) :=
  a.op .tile

theorem Has.cons {x : I → B} {y : I → List B} (a : Has c x) (b : Has c y) :
    Has c (fun i => x i :: y i) := (a.pair b).op .cons

theorem Has.and {x : I → Bool} {y : I → Bool} (a : Has c x) (b : Has c y) :
    Has c (fun i => x i && y i) := (a.pair b).op .and

theorem Has.or {x : I → Bool} {y : I → Bool} (a : Has c x) (b : Has c y) :
    Has c (fun i => x i || y i) := (a.pair b).op .or

theorem Has.nadd {x : I → ℕ} {y : I → ℕ} (a : Has c x) (b : Has c y) :
    Has c (fun i => x i + y i) := (a.pair b).op .nadd

theorem Has.nsub {x : I → ℕ} {y : I → ℕ} (a : Has c x) (b : Has c y) :
    Has c (fun i => x i - y i) := (a.pair b).op .nsub

theorem Has.nlt {x : I → ℕ} {y : I → ℕ} (a : Has c x) (b : Has c y) :
    Has c (fun i => decide (x i < y i)) := (a.pair b).op .nlt

theorem Has.nle {x : I → ℕ} {y : I → ℕ} (a : Has c x) (b : Has c y) :
    Has c (fun i => decide (x i ≤ y i)) := (a.pair b).op .nle

theorem Has.neq {x : I → ℕ} {y : I → ℕ} (a : Has c x) (b : Has c y) :
    Has c (fun i => decide (x i = y i)) := (a.pair b).op .neq

theorem Has.add {x : I → ℝ} {y : I → ℝ} (a : Has c x) (b : Has c y) :
    Has c (fun i => x i + y i) := (a.pair b).op .add

theorem Has.sub {x : I → ℝ} {y : I → ℝ} (a : Has c x) (b : Has c y) :
    Has c (fun i => x i - y i) := (a.pair b).op .sub

theorem Has.mul {x : I → ℝ} {y : I → ℝ} (a : Has c x) (b : Has c y) :
    Has c (fun i => x i * y i) := (a.pair b).op .mul

theorem Has.div {x : I → ℝ} {y : I → ℝ} (a : Has c x) (b : Has c y) :
    Has c (fun i => x i / y i) := (a.pair b).op .div

theorem Has.lt {x : I → ℝ} {y : I → ℝ} (a : Has c x) (b : Has c y) :
    Has c (fun i => decide (x i < y i)) := (a.pair b).op .lt

theorem Has.le {x : I → ℝ} {y : I → ℝ} (a : Has c x) (b : Has c y) :
    Has c (fun i => decide (x i ≤ y i)) := (a.pair b).op .le

theorem Has.eq {x : I → ℝ} {y : I → ℝ} (a : Has c x) (b : Has c y) :
    Has c (fun i => decide (x i = y i)) := (a.pair b).op .eq

theorem Has.min {x : I → ℝ} {y : I → ℝ} (a : Has c x) (b : Has c y) :
    Has c (fun i => min (x i) (y i)) := (a.pair b).op .min

theorem Has.max {x : I → ℝ} {y : I → ℝ} (a : Has c x) (b : Has c y) :
    Has c (fun i => max (x i) (y i)) := (a.pair b).op .max

theorem Ctx.unit (c : Ctx I A) : Has c (fun _ => ()) :=
  c.input.op (Op.unit)

theorem Ctx.W (c : Ctx I A) : Has c (fun _ => Universal.W) :=
  c.input.op (Op.width)

theorem Ctx.H (c : Ctx I A) : Has c (fun _ => Universal.H) :=
  c.input.op (Op.height)

theorem Ctx.nat (c : Ctx I A) (k : ℕ) : Has c (fun _ => k) :=
  c.input.op (Op.nat k)

theorem Ctx.flag (c : Ctx I A) (b : Bool) : Has c (fun _ => b) :=
  c.input.op (Op.flag b)

theorem Ctx.nil (c : Ctx I A) : Has c (fun _ => ([] : List B)) :=
  c.input.op (Op.nil)

theorem Ctx.none (c : Ctx I A) : Has c (fun _ => (Option.none : Option B)) :=
  c.input.op (Op.none)

theorem Ctx.r (c : Ctx I A) (k : ℕ) : Has c (fun _ => (k:ℝ)) := c.input.op (.num k)
theorem Ctx.zero (c : Ctx I A) : Has c (fun _ => (0:ℝ)) := by simpa using c.r 0
theorem Ctx.one (c : Ctx I A) : Has c (fun _ => (1:ℝ)) := by simpa using c.r 1
theorem Ctx.two (c : Ctx I A) : Has c (fun _ => (2:ℝ)) := by simpa using c.r 2
theorem Ctx.eps (c : Ctx I A) : Has c (fun _ => ε) := by
  simpa [ε] using c.one.div (c.r 1000)
theorem Ctx.C (c : Ctx I A) : Has c (fun _ => Universal.C) := c.W.mul c.H
theorem Ctx.delta (c : Ctx I A) : Has c (fun _ => δ) := c.one.sub (c.C.div c.two)
theorem Ctx.diff (c : Ctx I A) : Has c (fun _ => Δ) := c.W.sub c.H

theorem Has.sq {x : I → ℝ} (a : Has c x) : Has c (fun i => x i ^ 2) :=
  (a.mul a).congr fun _ => (pow_two _).symm

theorem Has.make {x : I → Tile} (w : Has c fun i => (x i).w)
    (h : Has c fun i => (x i).h) (k : Has c fun i => (x i).label) : Has c x :=
  (w.pair (h.pair k)).follow .tile (c.const 1) (fun _ => .tile _)

theorem Has.turn {x : I → Tile} (a : Has c x) : Has c fun i => (x i).turn :=
  Has.make a.h a.w a.label

theorem Has.areaT {x : I → Tile} (a : Has c x) : Has c fun i => (x i).area :=
  a.w.mul a.h

theorem Has.put {x : I → Tile} {y z : I → ℝ} (a : Has c x) (b : Has c y) (d : Has c z) :
    Has c fun i => Place.mk (x i) (y i) (z i) :=
  (a.pair (b.pair d)).op .put

theorem Has.item {x : I → Item} (p : Has c fun i => (x i).p)
    (q : Has c fun i => (x i).q) : Has c x :=
  (p.pair q).follow .item (c.const 1) (fun _ => .item _)

theorem Has.unchanged {x : I → Tile} (a : Has c x) : Has c fun i => Alg.unchanged (x i) :=
  Has.item a a

variable {s t : I → List B} {x : I → B}

theorem Has.get {v : I → Option B} (a : Has c v) (e : ∀ i, v i = Option.some (x i)) :
    Has c x := a.follow .get (c.const 1) (fun i => by rw [e]; exact .get _)

theorem Has.getL {v : I → B ⊕ D} (a : Has c v) (e : ∀ i, v i = Sum.inl (x i)) :
    Has c x := a.follow .getL (c.const 1) (fun i => by rw [e]; exact .getL _)

theorem Has.getR {v : I → D ⊕ B} (a : Has c v) (e : ∀ i, v i = Sum.inr (x i)) :
    Has c x := a.follow .getR (c.const 1) (fun i => by rw [e]; exact .getR _)

theorem Has.headOf (a : Has c s) (e : ∀ i, ∃ r, s i = x i :: r) : Has c x :=
  a.follow .head (c.const 1) (fun i => by obtain ⟨r,h⟩ := e i;rw [h];exact .head _ _)

theorem Has.head (a : Has c s) (h : ∀ i, s i ≠ []) : Has c fun i => (s i).head (h i) :=
  a.headOf fun i => ⟨_,(List.cons_head_tail (h i)).symm⟩

theorem Has.single (a : Has c x) : Has c (fun i => [x i]) := a.cons c.nil

theorem Has.cat (a : Has c s) (b : Has c t) (e : Size c s) :
    Has c fun i => s i ++ t i :=
  (a.pair b).follow .cat e.len.inc (fun _ => .cat _ _)

theorem Has.rev (a : Has c s) (e : Size c s) : Has c fun i => (s i).reverse :=
  a.follow .rev e.len.inc (fun _ => .rev _)

theorem Has.cut {j : I → ℕ} (a : Has c s) (b : Has c j) (e : Size c s) :
    Has c fun i => ((s i).take (j i),(s i).drop (j i)) :=
  (b.pair a).follow .cut e.len.inc (fun _ => .cut _ _)

theorem Ctx.slots (c : Ctx I A) : Has c (fun i => Alg.slots (c.g i).m (c.g i).n) :=
  ⟨.size,1,fun i => ⟨_,.size _,by simp⟩⟩

theorem Has.lookup {u : I → ℝ} (a : Has c u)
    (g : ∀ i, Grid (c.g i).m (c.g i).n) (h : ∀ i, 0 < u i) (b : ∀ i, u i ≤ 1) :
    Has c fun i => ((locate (g i) (u i) (h i) (b i)).i,(locate (g i) (u i) (h i) (b i)).val) :=
  a.follow .lookup (c.const 1) (fun i => by rw [same_grid (g i)];exact .lookup _ _ _ _)

theorem Has.sort {m : I → ℕ} (k : ∀ i, B → Fin (m i)) (v : I → B → D)
    (a : Has c m) (b : Has c fun i => (s i).map fun x => ((k i x).val,v i x))
    (u : Bound c m) (e : Size c s) :
    Has c fun i => (bucketSort (k i) (s i)).data.map (v i) := by
  apply (a.pair b).follow .sort ((u.add e.len).mul 5).inc
  intro i
  rw [← scatter_sort]
  simpa only [List.length_map] using Eval.sort (g := c.g i) (m i)
    ((s i).map fun x => ((k i x).val,v i x))

end Universal.RAM
