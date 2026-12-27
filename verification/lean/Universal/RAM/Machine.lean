import Universal.Complexity

/-! # A small language for the cost proof

Programs have no calls to Lean functions supplied by the programmer.
The argument of an atom must be one of the operations listed below.
All data passed around by a program are words or pointers. Lists store
their length at the head. Calls, including returns, are charged. A grid
access counts as one macro step here. We expand the cost of this step
at the end, using the two implementations in Round.

Scatter is the usual counting sort with one linked list per array
cell. The order within a bucket is specified, including ties. -/

noncomputable section
namespace Universal.RAM
open Alg

structure Config where
  m : Model
  n : ℕ

def cfg (m : Model) (n : ℕ) : Config := ⟨m,n⟩

variable {A B C D X Y : Type}

inductive Op : {A B : Type} → (A → B) → Prop where
  | copy {A : Type} : Op (id : A → A)
  | left {A B : Type} : Op (Prod.fst : A × B → A)
  | right {A B : Type} : Op (Prod.snd : A × B → B)
  | unit {A : Type} : Op (fun _ : A => ())
  | inl {A B : Type} : Op (Sum.inl : A → A ⊕ B)
  | inr {B A : Type} : Op (Sum.inr : B → A ⊕ B)
  | tag {A B : Type} : Op (Sum.isLeft : A ⊕ B → Bool)
  | none {A B : Type} : Op (fun _ : A => (Option.none : Option B))
  | some {A : Type} : Op (Option.some : A → Option A)
  | isSome {A : Type} : Op (Option.isSome : Option A → Bool)
  | nil {A B : Type} : Op (fun _ : A => ([] : List B))
  | cons {A : Type} : Op (fun p : A × List A => p.1 :: p.2)
  | len {A : Type} : Op (List.length : List A → ℕ)
  | empty {A : Type} : Op (List.isEmpty : List A → Bool)
  | tail {A : Type} : Op (List.tail : List A → List A)
  | flag {A : Type} (b : Bool) : Op (fun _ : A => b)
  | neg : Op (fun b : Bool => !b)
  | and : Op (fun p : Bool × Bool => p.1 && p.2)
  | or : Op (fun p : Bool × Bool => p.1 || p.2)
  | nat {A : Type} (n : ℕ) : Op (fun _ : A => n)
  | nadd : Op (fun p : ℕ × ℕ => p.1 + p.2)
  | nsub : Op (fun p : ℕ × ℕ => p.1 - p.2)
  | nlt : Op (fun p : ℕ × ℕ => decide (p.1 < p.2))
  | nle : Op (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
  | neq : Op (fun p : ℕ × ℕ => decide (p.1 = p.2))
  | num {A : Type} (k : ℕ) : Op (fun _ : A => (k : ℝ))
  | width {A : Type} : Op (fun _ : A => W)
  | height {A : Type} : Op (fun _ : A => H)
  | add : Op (fun p : ℝ × ℝ => p.1 + p.2)
  | sub : Op (fun p : ℝ × ℝ => p.1 - p.2)
  | mul : Op (fun p : ℝ × ℝ => p.1 * p.2)
  | div : Op (fun p : ℝ × ℝ => p.1 / p.2)
  | min : Op (fun p : ℝ × ℝ => Min.min p.1 p.2)
  | max : Op (fun p : ℝ × ℝ => Max.max p.1 p.2)
  | lt : Op (fun p : ℝ × ℝ => decide (p.1 < p.2))
  | le : Op (fun p : ℝ × ℝ => decide (p.1 ≤ p.2))
  | eq : Op (fun p : ℝ × ℝ => decide (p.1 = p.2))
  | w : Op Tile.w
  | h : Op Tile.h
  | label : Op Tile.label
  | p : Op Item.p
  | q : Op Item.q
  | tile : Op Place.toTile
  | x : Op Place.x
  | y : Op Place.y
  | put : Op (fun p : Tile × ℝ × ℝ => Place.mk p.1 p.2.1 p.2.2)

inductive Code : Type → Type → Type 1 where
  | atom {A B : Type} {f : A → B} (ok : Op f) : Code A B
  | pair {X A B : Type} : Code X A → Code X B → Code X (A × B)
  | seq {A B C : Type} : Code A B → Code B C → Code A C
  | branch {A B : Type} : Code A Bool → Code A B → Code A B → Code A B
  | head {A : Type} : Code (List A) A
  | get {A : Type} : Code (Option A) A
  | getL {A B : Type} : Code (A ⊕ B) A
  | getR {A B : Type} : Code (A ⊕ B) B
  | tile : Code (ℝ × ℝ × ℕ) Tile
  | item : Code (Tile × Tile) Item
  | cat {A : Type} : Code (List A × List A) (List A)
  | rev {A : Type} : Code (List A) (List A)
  | cut {A : Type} : Code (ℕ × List A) (List A × List A)
  | sort {A : Type} : Code (ℕ × List (ℕ × A)) (List A)
  | size {A : Type} : Code A ℕ
  | lookup : Code ℝ (ℕ × ℝ)
  | call {A B C : Type} : Code A (B ⊕ C × A) → Code (C × B) (B ⊕ A) → Code A B

/-- The array has m legal buckets. Malformed keys are discarded. -/
def bins (m : ℕ) : List (ℕ × A) → Array (List A)
  | [] => Array.replicate m []
  | (k,v) :: xs =>
    let t := bins m xs
    if h : k < t.size then t.set k (v :: t[k]) else t

def scatter (m : ℕ) (xs : List (ℕ × A)) : List A :=
  (bins m xs).toList.flatten.reverse

inductive Eval (g : Config) : {A B : Type} → Code A B → A → B → ℕ → Prop where
  | atom {A B : Type} {f : A → B} (ok : Op f) (x : A) : Eval g (.atom ok) x (f x) 1
  | pair {X A B : Type} {p : Code X A} {q : Code X B} {x : X} {a : A} {b : B} {i j : ℕ} :
    Eval g p x a i → Eval g q x b j → Eval g (.pair p q) x (a,b) (i+j+1)
  | seq {A B C : Type} {p : Code A B} {q : Code B C} {a : A} {b : B} {c : C} {i j : ℕ} :
    Eval g p a b i → Eval g q b c j → Eval g (.seq p q) a c (i+j+1)
  | yes {A B : Type} {p : Code A Bool} {q r : Code A B} {a : A} {b : B} {i j : ℕ} :
    Eval g p a true i → Eval g q a b j → Eval g (.branch p q r) a b (i+j+1)
  | no {A B : Type} {p : Code A Bool} {q r : Code A B} {a : A} {b : B} {i j : ℕ} :
    Eval g p a false i → Eval g r a b j → Eval g (.branch p q r) a b (i+j+1)
  | head {A : Type} (a : A) (s : List A) : Eval g .head (a :: s) a 1
  | get {A : Type} (a : A) : Eval g .get (some a) a 1
  | getL {A B : Type} (a : A) : Eval g (Code.getL (B := B)) (.inl a) a 1
  | getR {B A : Type} (b : B) : Eval g (Code.getR (A := A)) (.inr b) b 1
  | tile (t : Tile) : Eval g .tile (t.w,t.h,t.label) t 1
  | item (a : Item) : Eval g .item (a.p,a.q) a 1
  | cat {A : Type} (s t : List A) : Eval g .cat (s,t) (s ++ t) (s.length+1)
  | rev {A : Type} (s : List A) : Eval g .rev s s.reverse (s.length+1)
  | cut {A : Type} (i : ℕ) (s : List A) : Eval g .cut (i,s) (s.take i,s.drop i) (s.length+1)
  | sort {A : Type} (m : ℕ) (s : List (ℕ × A)) : Eval g .sort (m,s) (scatter m s) (5*(m+s.length)+1)
  | size {A : Type} (a : A) : Eval g .size a (slots g.m g.n) 1
  | lookup (hn : 0 < g.n) (x : ℝ) (h : 0 < x) (b : x ≤ 1) :
    Eval g .lookup x ((locate (grid g.m g.n hn) x h b).i,
      (locate (grid g.m g.n hn) x h b).val) 1
  | done {A B C : Type} {p : Code A (B ⊕ C × A)} {q : Code (C × B) (B ⊕ A)}
      {x : A} {y : B} {i : ℕ} :
    Eval g p x (.inl y) i → Eval g (.call p q) x y (i+1)
  | back {A B C : Type} {p : Code A (B ⊕ C × A)} {q : Code (C × B) (B ⊕ A)}
      {x a : A} {b y : B} {c : C} {i j k : ℕ} :
    Eval g p x (.inr (c,a)) i → Eval g (.call p q) a b j →
    Eval g q (c,b) (.inl y) k → Eval g (.call p q) x y (i+j+k+2)
  | again {A B C : Type} {p : Code A (B ⊕ C × A)} {q : Code (C × B) (B ⊕ A)}
      {x a z : A} {b y : B} {c : C} {i j k l : ℕ} :
    Eval g p x (.inr (c,a)) i → Eval g (.call p q) a b j →
    Eval g q (c,b) (.inr z) k → Eval g (.call p q) z y l →
    Eval g (.call p q) x y (i+j+k+l+3)

end Universal.RAM
