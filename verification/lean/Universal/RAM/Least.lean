import Universal.RAM.Edge

/-! # The least-width remaining piece and the two final tests -/

noncomputable section
namespace Universal.RAM
open Alg

section
variable {M : Model} {n : ℕ} {P A R : Tiles} {S t : Tile} (i : Tests P S A t R)
    (a : Plan A (q P) S.h) (h : P.length ≤ n)

theorem last_nil (e : R = []) (j : Tests P S A t []) :
    (lastTwo M n R i a h).val.output.data = (Alg.one M n j a h).val.output.data := by
  subst R
  rfl

theorem last_one {b : Tile} (e : R = [b]) (j : Tests P S A t [b]) :
    (lastTwo M n R i a h).val.output.data = (Alg.two M n j a h).val.output.data := by
  subst R
  rfl
end

variable {I X : Type} {c : Ctx I X} {P A R : I → Tiles} {S t : I → Tile}
  {gap : ∀ i, Plan (A i) (Universal.q (P i)) (S i).h}

theorem Has.lastTwo (k : Scale c) (p : Has c P) (s : Has c S) (x : Has c t) (r : Has c R)
    (a : Draw c fun i => (gap i).output.data)
    (v : ∀ i, Tests (P i) (S i) (A i) (t i) (R i)) (len : ∀ i, (P i).length ≤ (c.g i).n) :
    Has c fun i => (Alg.lastTwo (c.g i).m (c.g i).n (R i) (v i) (gap i) (len i)).val.output.data := by
  apply r.byList
  · intro J j e
    have w (i : J) : Tests (P (j i)) (S (j i)) (A (j i)) (t (j i)) [] := e i ▸ v _
    apply (Has.onePiece (k.pull j) (p.pull j) (s.pull j) (x.pull j) (a.pull j) w
      (fun i => len (j i))).congr
    exact fun i => (last_nil _ _ _ (e i) _).symm
  · intro J j b y e h _
    have tail (i : J) : R (j i) = [b i] := by
      have w : Tests (P (j i)) (S (j i)) (A (j i)) (t (j i)) (b i :: y i) := e i ▸ v _
      rw [e i]
      cases he : y i with
      | nil => rfl
      | cons z r =>
        rw [he] at w
        exact w.at_most_two.elim
    have w (i : J) : Tests (P (j i)) (S (j i)) (A (j i)) (t (j i)) [b i] := tail i ▸ v _
    apply (Has.twoPiece (k.pull j) (p.pull j) (s.pull j) (x.pull j) h (a.pull j) w
      (fun i => len (j i))).congr
    exact fun i => (last_one _ _ _ (tail i) _).symm

theorem Has.least (k : Scale c) (p : Has c P) (s : Has c S) (x : Has c t) (r : Has c R)
    (a : Draw c fun i => (gap i).output.data)
    (v : ∀ i, Least (P i) (S i) (A i) (t i) (R i))
    (len : ∀ i, (P i).length+(R i).length+2 ≤ (c.g i).n) :
    Has c fun i => (Alg.testLeast (c.g i).m (c.g i).n (v i) (gap i) (len i)).val.output.data := by
  have few (i : I) : Few (R i) := Nat.le_of_succ_le (largeFew (v i).toShort)
  have n : Size c R := (c.const limit).le few
  have z := (r.sortHeights few).cat x.turn.single (n.bands _)
  simp only [Alg.testLeast]
  apply dispatch (fun _ => display) (fun _ => showJob)
  · exact Has.singleTest (g := gap) k p c.H c.W (s.cons (x.cons r)) s.h a _ _ _ _ _ _ _ _
  · intro J j ans e h
    exact h
  · intro J j fail eq
    apply dispatch (fun _ => display) (fun _ => showJob)
    · exact Has.exactTest (g := fun i => gap (j i)) (k.pull j) (p.pull j) (c.H.pull j)
        (c.W.pull j) (s.pull j) (s.pull j) (z.pull j) (a.pull j) _ _ _ _ _ _ _ _ _
    · intro K u ans e h
      exact h
    · intro K u err e
      let w := j ∘ u
      simp only [showJob]
      exact Has.lastTwo (k.pull w) (p.pull w) (s.pull w) (x.pull w) (r.pull w) (a.pull w) _ _

end Universal.RAM
