import Universal.RAM.Least

/-! # Completing the shorter-base algorithm -/

noncomputable section
namespace Universal.RAM
open Alg

theorem and_cases {p q : Prop} {u : p ∧ q → Type} (h : p ∧ q)
    (f : ∀ a b, u ⟨a,b⟩) :
    And.casesOn (motive := u) h f = f h.1 h.2 := by
  cases h; rfl

theorem short_nil {P A N : Tiles} {S : Tile} {M : Model} {n : ℕ}
    (g : Grid M n) (i : Short P S A N) (gap : Plan A (q P) S.h)
    (len : P.length+A.length+N.length+1 ≤ n) (e : N = []) (j : Short P S A [])
    (count : P.length+A.length ≤ n) :
    (endShort g i gap len).val.output.data = (alone g j count gap).val.output.data := by
  subst N
  rfl

variable {I X : Type} {c : Ctx I X} {P A N T : I → Tiles} {S F : I → Tile}

theorem Has.endShort {gap : ∀ i, Plan (A i) (Universal.q (P i)) (S i).h}
    (k : Scale c) (p : Has c P) (s : Has c S) (a : Has c A) (r : Has c N)
    (y : Draw c fun i => (gap i).output.data)
    (g : ∀ i, Grid (c.g i).m (c.g i).n) (v : ∀ i, Short (P i) (S i) (A i) (N i))
    (len : ∀ i, (P i).length+(A i).length+(N i).length+1 ≤ (c.g i).n) :
    Has c fun i => (Alg.endShort (g i) (v i) (gap i) (len i)).val.output.data := by
  apply r.list
  · have w (i : {i // N i = []}) : Short (P i.1) (S i.1) (A i.1) [] := Eq.mp (congrArg (Short (P i.1) (S i.1) (A i.1)) i.2) (v i.1)
    have b (i : {i // N i = []}) : (P i.1).length+(A i.1).length ≤ (c.g i.1).n := by
      have := len i.1
      omega
    apply (Has.alone k.res p.res s.res a.res y.res (fun i => g i.1) w b).congr
    intro i
    exact (short_nil _ _ _ _ i.2 _ _).symm
  · let J := {i // N i ≠ []}
    have h (i : J) : ¬(N i.1).isEmpty = true := by simpa using i.2
    have n : Size c N := k.size fun i => by have := len i;omega
    have t := (r.res (p := fun i => N i ≠ [])).best n.res (fun q => -q.w)
      (fun _ q => q.w.negativeR) (fun i => i.2)
    simp only [Alg.endShort,h]
    exact Has.least k.res p.res s.res t.fst t.snd y.res _ _

theorem Has.afterShort (k : Scale c) (p : Has c P) (s : Has c S) (r : Has c T) (f : Has c F)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (v : ∀ i, Trial (P i) (S i) (T i) (F i) H W (c.g i).n)
    (h : ∀ i, Failure (P i) (S i) (T i) (F i) H W []) :
    Has c fun i => (Alg.afterShort (g i) (v i) (h i)).val.output.data := by
  have n : Size c P := k.size fun i => by have := (v i).size;omega
  have m : Size c T := k.size fun i => by have := (v i).size;omega
  have q : Has c fun i => Universal.q (P i) := c.H.sub (p.width n)
  have z : Has c fun i => shortTarget (P i) (S i) (F i) :=
    (p.eta n s f c.H c.W).sub ((s.h.sub f.h).mul s.w)
  let pred := fun i (p : Tile) => p.w ≤ Universal.q (P i)
  let b := (c.each (fun i => Universal.q (P i)) T).input
  have a := r.parts m q pred (b.snd.w.le b.fst)
  have na := (m.ofParts pred).1
  simp only [Alg.afterShort]
  apply fork (fun _ => showJob) (z.le (a.fst.area na))
  · intro J j he
    simp only [showJob]
    apply Has.recheck (k.pull j)
    · exact p.pull j
    · exact s.pull j
    · exact f.pull j
    · exact c.H.pull j
    · exact c.W.pull j
    · exact a.fst.pull j
    · exact (s.cons a.snd).pull j
    · exact z.pull j
  · intro J j he
    simp only [showJob,perm_eq]
    refine Has.endShort (k.pull j) (p.pull j) (s.pull j) (a.fst.pull j) (a.snd.pull j)
      ?_ (fun i => g (j i)) ?_ ?_
    refine Draw.ofPlan ?_ (na.pull j)
    apply Has.whole (k.pull j)
    · exact p.pull j
    · exact s.pull j
    · exact c.H.pull j
    · exact a.fst.pull j

end Universal.RAM
