import Universal.RAM.Sorting
import Universal.RAM.Sweep
import Universal.RAM.Overflow
import Universal.RAM.Turn

/-! # Interfaces for applying the machine lemmas to the construction -/

noncomputable section
namespace Universal.RAM
open Alg

variable {I A B Y : Type} {c : Ctx I A}

def Scale (c : Ctx I A) : Prop := Bound c fun i => (c.g i).n
theorem Scale.b (a : Scale c) : Bound c fun i => (c.g i).n := a
theorem Scale.size {l : I → List B} (a : Scale c) (e : ∀ i, (l i).length ≤ (c.g i).n) :
    Size c l := a.b.le e
theorem Scale.res (a : Scale c) {p : I → Prop} : Scale (c.on p) := a.b.res
theorem Scale.pull {J : Type} (a : Scale c) (j : J → I) : Scale (c.pull j) := a.b.pull j

theorem Has.byList {s : I → List B} {x : I → Y} (h : Has c s)
    (a : ∀ {J : Type} (j : J → I), (∀ i, s (j i) = []) → Has (c.pull j) (fun i => x (j i)))
    (b : ∀ {J : Type} (j : J → I) (t : J → B) (r : J → List B), (∀ i, s (j i) = t i :: r i) →
      Has (c.pull j) t → Has (c.pull j) r → Has (c.pull j) (fun i => x (j i))) : Has c x := by
  apply h.list
  · exact a _ fun i => i.2
  · let j := Subtype.val (p := fun i => s i ≠ [])
    exact b j (fun i => (s i.1).head i.2) (fun i => (s i.1).tail)
      (fun i => (List.cons_head_tail i.2).symm) ((h.pull j).head fun i => i.2) (h.tail.pull _)

theorem Has.byTest {p : I → Prop} [∀ i, Decidable (p i)] {x : I → Y}
    (a : Has c fun i => decide (p i))
    (b : ∀ {J : Type} (j : J → I), (∀ i, p (j i)) → Has (c.pull j) (fun i => x (j i)))
    (d : ∀ {J : Type} (j : J → I), (∀ i, ¬p (j i)) → Has (c.pull j) (fun i => x (j i))) :
    Has c x := by
  apply a.split
  · exact b _ fun i => i.2
  · exact d _ fun i => i.2

theorem Has.zeroCases {y : Y} {x : I → Y} (a : ∀ _ : I, False) (h : Has c (fun _ => y)) : Has c x :=
  h.congr fun i => (a i).elim

theorem Has.impossible {x : I → Plot} (a : ∀ _ : I, False) : Has c x :=
  c.nil.congr fun i => (a i).elim

theorem Has.nothing {x : I → Option B} (a : ∀ _ : I, False) : Has c x :=
  c.none.congr fun i => (a i).elim

theorem Has.canvasCases {l : I → Tiles} {R : I → Zone} {p : I → Prop} {x : I → Y}
    {v : ∀ i, Verdict (Canvas (l i) (R i)) (p i)}
    (h : Has c fun i => picture (v i)) (n : Size c l)
    (a : ∀ {J : Type} (j : J → I) (z : ∀ i, Canvas (l (j i)) (R (j i))),
      (∀ i, v (j i) = .yes (z i)) → Draw (c.pull j) (fun i => (z i).data) →
      Has (c.pull j) (fun i => x (j i)))
    (b : ∀ {J : Type} (j : J → I) (e : ∀ i, p (j i)), (∀ i, v (j i) = .no (e i)) →
      Has (c.pull j) (fun i => x (j i))) : Has c x := by
  apply Has.verdict (v := v) (f := fun _ => Canvas.data) h _ b
  intro J j z e h'
  exact a j z e (Draw.ofCanvas h' (n.pull j))

theorem Has.planCases {l : I → Tiles} {w h : I → ℝ} {p : I → Prop} {x : I → Y}
    {v : ∀ i, Verdict (Plan (l i) (w i) (h i)) (p i)}
    (a : Has c fun i => drawing (v i)) (n : Size c l)
    (b : ∀ {J : Type} (j : J → I) (z : ∀ i, Plan (l (j i)) (w (j i)) (h (j i))),
      (∀ i, v (j i) = .yes (z i)) → Draw (c.pull j) (fun i => (z i).output.data) →
      Has (c.pull j) (fun i => x (j i)))
    (d : ∀ {J : Type} (j : J → I) (e : ∀ i, p (j i)), (∀ i, v (j i) = .no (e i)) →
      Has (c.pull j) (fun i => x (j i))) : Has c x := by
  apply Has.verdict (v := v) (f := fun _ u => u.output.data) a _ d
  intro J j z e h'
  exact b j z e (Draw.ofPlan h' (n.pull j))

theorem Has.asDraw {l : I → Tiles} {w h : I → ℝ} {z : ∀ i, Plan (l i) (w i) (h i)}
    (a : Has c fun i => (z i).output.data) (n : Size c l) :
    Draw c (fun i => (z i).output.data) := Draw.ofPlan a n

end Universal.RAM
