import Universal.RAM.Trials

/-! # Composing a certificate with the continuation of a test

Conditions which are only used in correctness proofs do not enter
the program. A failed branch receives no data beyond the failure bit.
The restriction of its domain records what this bit proves. -/

noncomputable section
namespace Universal.RAM
open Alg

variable {I A B D : Type} {c : Ctx I A} {X Y : I → Type} {p : I → Prop}

theorem dispatch (f : ∀ i, X i → B) (g : ∀ i, Y i → D)
    {v : ∀ i, Verdict (X i) (p i)}
    {a : ∀ i, ∀ x, v i = .yes x → Y i}
    {b : ∀ i, ∀ h, v i = .no h → Y i}
    (test : Has c (fun i => erase (f i) (v i)))
    (yes : ∀ {J : Type} (j : J → I) (x : ∀ i, X (j i)) (e : ∀ i, v (j i) = .yes (x i)),
      Has (c.pull j) (fun i => f (j i) (x i)) →
      Has (c.pull j) (fun i => g (j i) (a (j i) (x i) (e i))))
    (no : ∀ {J : Type} (j : J → I) (h : ∀ i, p (j i)) (e : ∀ i, v (j i) = .no (h i)),
      Has (c.pull j) (fun i => g (j i) (b (j i) (h i) (e i)))) :
    Has c (fun i => g i (Verdict.casesOn (motive := fun z => v i = z → Y i)
      (v i) (a i) (b i) rfl)) := by
  apply test.verdict
  · intro J j x e h
    apply (yes j x e h).congr
    exact fun i => congrArg (g (j i)) (match_yes (e i) (a (j i)) (b (j i))).symm
  · intro J j h e
    apply (no j h e).congr
    exact fun i => congrArg (g (j i)) (match_no (e i) (a (j i)) (b (j i))).symm

theorem dispatchNo (f : ∀ i, X i → B) (g : ∀ i, Y i → Plot)
    {v : ∀ i, Verdict (X i) (p i)}
    {a : ∀ i, ∀ x, v i = .yes x → Y i}
    {b : ∀ i, ∀ h, v i = .no h → False}
    (test : Has c (fun i => erase (f i) (v i)))
    (yes : ∀ {J : Type} (j : J → I) (x : ∀ i, X (j i)) (e : ∀ i, v (j i) = .yes (x i)),
      Has (c.pull j) (fun i => f (j i) (x i)) →
      Has (c.pull j) (fun i => g (j i) (a (j i) (x i) (e i)))) :
    Has c (fun i => g i (Verdict.casesOn (motive := fun z => v i = z → Y i)
      (v i) (a i) (fun h e => False.elim (b i h e)) rfl)) :=
  dispatch f g test yes (fun j h e => Has.impossible (fun i => b (j i) (h i) (e i)))

theorem fork (g : ∀ i, Y i → D) [∀ i, Decidable (p i)]
    {a : ∀ i, p i → Y i} {b : ∀ i, ¬p i → Y i}
    (test : Has c fun i => decide (p i))
    (yes : ∀ {J : Type} (j : J → I) (e : ∀ i, p (j i)),
      Has (c.pull j) (fun i => g (j i) (a (j i) (e i))))
    (no : ∀ {J : Type} (j : J → I) (e : ∀ i, ¬p (j i)),
      Has (c.pull j) (fun i => g (j i) (b (j i) (e i)))) :
    Has c fun i => g i (dite (p i) (a i) (b i)) := by
  apply test.byTest
  · intro J j h
    exact (yes j h).congr fun i => by rw [dite_eq_left (h i)]
  · intro J j h
    exact (no j h).congr fun i => by rw [dite_eq_right (h i)]

def display {l : Tiles} {w h : ℝ} (a : Plan l w h) := a.output.data
def showJob {l : Tiles} {w h : ℝ} {M : Model} {n k : ℕ} (a : Job M n k (Plan l w h)) :=
  a.val.output.data
def verdictJob {l : Tiles} {w h : ℝ} {M : Model} {n k : ℕ} {p : Prop}
    (a : Job M n k (Verdict (Plan l w h) p)) := drawing a.val

theorem Draw.len_plan {l : I → Tiles} {w h : I → ℝ} {p : ∀ i, Plan (l i) (w i) (h i)}
    (z : Has c (fun i => display (p i))) (u : Size c l) :
    Draw c fun i => (p i).output.data := ⟨z,u.le fun i => (p i).output.length.le⟩

end Universal.RAM
