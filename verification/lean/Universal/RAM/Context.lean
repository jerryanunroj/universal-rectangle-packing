import Universal.RAM.Run

/-! # Uniform bounds

A context is a family of valid instances. The code sees the grid and
the input, never the index. The size measure can depend on the instance
and need not be computable. A single program and a single multiplier
must work for the entire family. -/

noncomputable section
namespace Universal.RAM
open Alg

structure Ctx (I A : Type) where
  g : I → Config
  arg : I → A
  w : I → ℕ

variable {I J A B D X : Type}

def Has (c : Ctx I A) (y : I → B) : Prop :=
  ∃ p : Code A B, ∃ k : ℕ, ∀ i, ∃ t, Eval (c.g i) p (c.arg i) (y i) t ∧
    t ≤ k * (c.w i + 1)

def Bound (c : Ctx I A) (f : I → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ k * (c.w i + 1)

def Size (c : Ctx I A) (s : I → List B) : Prop :=
  Bound c (fun i => (s i).length)

def Ctx.pull (c : Ctx I A) (f : J → I) : Ctx J A :=
  ⟨fun j => c.g (f j),fun j => c.arg (f j),fun j => c.w (f j)⟩

abbrev Ctx.on (c : Ctx I A) (p : I → Prop) := c.pull (Subtype.val (p := p))

variable {c : Ctx I A} {f h : I → ℕ} {x : I → B} {y : I → D}

theorem Bound.by_le (e : ∀ i, f i ≤ c.w i) : Bound c f :=
  ⟨1,fun i => by simpa using (e i).trans (Nat.le_succ _)⟩

theorem Ctx.base (c : Ctx I A) : Bound c c.w := Bound.by_le fun _ => le_rfl

theorem Ctx.const (c : Ctx I A) (k : ℕ) : Bound c (fun _ => k) :=
  ⟨k,fun _ => by simp [mul_add]⟩

theorem Bound.le (a : Bound c f) (e : ∀ i, h i ≤ f i) : Bound c h := by
  obtain ⟨k,hk⟩ := a
  exact ⟨k,fun i => (e i).trans (hk i)⟩

theorem Bound.add (a : Bound c f) (b : Bound c h) : Bound c (fun i => f i + h i) := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := b
  exact ⟨k+l,fun i => by rw [add_mul];exact Nat.add_le_add (hk i) (hl i)⟩

theorem Bound.mul (a : Bound c f) (b : ℕ) : Bound c (fun i => b*f i) := by
  obtain ⟨k,hk⟩ := a
  exact ⟨b*k,fun i => by rw [mul_assoc];exact Nat.mul_le_mul_left _ (hk i)⟩

theorem Bound.inc (a : Bound c f) : Bound c (fun i => f i + 1) := a.add (c.const _)

theorem Bound.pull (a : Bound c f) (j : J → I) : Bound (c.pull j) (fun i => f (j i)) := by
  obtain ⟨k,hk⟩ := a
  exact ⟨k,fun i => hk _⟩

theorem Bound.res (a : Bound c f) {p : I → Prop} : Bound (c.on p) (fun i => f i.1) :=
  a.pull _

variable {s : I → List B} {r : I → List D}

theorem Size.len (a : Size c s) : Bound c (fun i => (s i).length) := a
theorem Size.pull (a : Size c s) (j : J → I) : Size (c.pull j) (fun i => s (j i)) :=
  a.len.pull _
theorem Size.res (a : Size c s) {p : I → Prop} : Size (c.on p) (fun i => s i.1) :=
  a.len.res
theorem Size.le (a : Size c s) (e : ∀ i, (r i).length ≤ (s i).length) : Size c r :=
  a.len.le e
theorem Size.of_le (e : ∀ i, (s i).length ≤ c.w i) : Size c s := Bound.by_le e

theorem Has.pull (a : Has c x) (j : J → I) : Has (c.pull j) (fun i => x (j i)) := by
  obtain ⟨p,k,hk⟩ := a
  exact ⟨p,k,fun i => hk _⟩

theorem Has.res (a : Has c x) {p : I → Prop} : Has (c.on p) (fun i => x i.1) :=
  a.pull _

theorem Has.congr {z : I → B} (a : Has c x) (e : ∀ i, x i = z i) : Has c z :=
  funext e ▸ a

theorem Has.of_eq {z : I → B} (e : ∀ i, x i = z i) (a : Has c z) : Has c x :=
  a.congr fun i => (e i).symm

theorem Has.relax (a : Has c x) {d : Ctx I A} (g : ∀ i, c.g i = d.g i)
    (e : ∀ i, c.arg i = d.arg i) (w : Bound d c.w) : Has d x := by
  obtain ⟨p,k,hk⟩ := a
  obtain ⟨l,hl⟩ := w.inc.mul k
  refine ⟨p,l,fun i => ?_⟩
  rw [← g,← e]
  obtain ⟨t,ht,le⟩ := hk i
  exact ⟨t,ht,le.trans (hl i)⟩

theorem Has.use {d : Ctx J B} {z : J → D} (a : Has d z) (j : I → J)
    (v : Has c (fun i => d.arg (j i))) (w : Bound c (fun i => d.w (j i)))
    (g : ∀ i, d.g (j i) = c.g i := by intro; rfl) : Has c (fun i => z (j i)) := by
  obtain ⟨p,k,hk⟩ := v
  obtain ⟨q,l,hl⟩ := a
  obtain ⟨m,hm⟩ := (w.inc.mul l).inc
  refine ⟨p.seq q,k+m,fun i => ?_⟩
  obtain ⟨u,hu,lu⟩ := hk i
  obtain ⟨t,ht,lt⟩ := hl (j i)
  rw [g] at ht
  refine ⟨_,hu.seq ht,?_⟩
  rw [add_mul,add_assoc]
  exact Nat.add_le_add lu ((Nat.add_le_add_right lt 1).trans (hm i))

theorem Has.pair (a : Has c x) (b : Has c y) : Has c (fun i => (x i,y i)) := by
  obtain ⟨p,k,hk⟩ := a
  obtain ⟨q,l,hl⟩ := b
  refine ⟨p.pair q,k+l+1,fun i => ?_⟩
  obtain ⟨t,ht,lt⟩ := hk i
  obtain ⟨u,hu,lu⟩ := hl i
  refine ⟨_,ht.pair hu,?_⟩
  rw [add_mul,one_mul,add_mul]
  omega

theorem Has.follow (a : Has c x) (q : Code B D)
    (w : Bound c f) (e : ∀ i, Eval (c.g i) q (x i) (y i) (f i)) : Has c y := by
  obtain ⟨p,k,hk⟩ := a
  obtain ⟨l,hl⟩ := w.inc
  refine ⟨p.seq q,k+l,fun i => ?_⟩
  obtain ⟨t,ht,lt⟩ := hk i
  refine ⟨_,ht.seq (e i),?_⟩
  rw [add_mul,add_assoc]
  exact Nat.add_le_add lt (hl i)

theorem Ctx.input (c : Ctx I A) : Has c c.arg :=
  ⟨.atom .copy,1,fun i => ⟨_,.atom .copy _,by simp⟩⟩

theorem Has.op {v : B → D} (a : Has c x) (b : Op v) : Has c (fun i => v (x i)) :=
  a.follow (.atom b) (c.const 1) (fun _ => .atom b _)

theorem Has.ifTrue {p : I → Bool} (a : Has c p)
    (b : Has (c.on (fun i => p i = true)) (fun i => x i.1))
    (d : Has (c.on (fun i => p i = false)) (fun i => x i.1)) : Has c x := by
  obtain ⟨q,k,hk⟩ := a
  obtain ⟨s,l,hl⟩ := b
  obtain ⟨r,m,hm⟩ := d
  refine ⟨.branch q s r,k+l+m+1,fun i => ?_⟩
  obtain ⟨u,hu,lu⟩ := hk i
  cases e : p i with
  | true =>
    rw [e] at hu
    obtain ⟨t,ht,lt⟩ := hl ⟨i,e⟩
    change t ≤ l * (c.w i + 1) at lt
    exact ⟨_,hu.yes ht,by simp only [add_mul,one_mul];omega⟩
  | false =>
    rw [e] at hu
    obtain ⟨t,ht,lt⟩ := hm ⟨i,e⟩
    change t ≤ m * (c.w i + 1) at lt
    exact ⟨_,hu.no ht,by simp only [add_mul,one_mul];omega⟩

theorem Has.split {p : I → Prop} [∀ i, Decidable (p i)] (a : Has c (fun i => decide (p i)))
    (b : Has (c.on p) (fun i => x i.1))
    (d : Has (c.on (fun i => ¬p i)) (fun i => x i.1)) : Has c x := by
  apply a.ifTrue
  · exact b.pull (fun i : {i // decide (p i) = true} => ⟨i.1,of_decide_eq_true i.2⟩)
  · exact d.pull (fun i : {i // decide (p i) = false} => ⟨i.1,of_decide_eq_false i.2⟩)

theorem Has.ite {p : I → Prop} [∀ i, Decidable (p i)] (a : Has c (fun i => decide (p i)))
    {z : I → B} (b : Has c x) (d : Has c z) :
    Has c (fun i => if p i then x i else z i) := by
  apply a.split
  · exact b.res.congr fun i => (ite_eq_left i.2).symm
  · exact d.res.congr fun i => (ite_eq_right i.2).symm

end Universal.RAM
