import Universal.RAM.Draw
import Universal.RAM.Cursor

/-! # Erasing proofs from a test result -/

noncomputable section
namespace Universal.RAM
open Alg
variable {I A B X : Type} {c : Ctx I A}

theorem match_yes {p : Prop} {v : Verdict A p} {a : A} (e : v = .yes a)
    (f : ∀ u, v = .yes u → B) (g : ∀ w, v = .no w → B) :
    Verdict.rec (motive := fun z => v = z → B) f g v rfl = f a e := by
  subst v
  rfl

theorem match_no {p : Prop} {v : Verdict A p} {w : p} (e : v = .no w)
    (f : ∀ u, v = .yes u → B) (g : ∀ w, v = .no w → B) :
    Verdict.rec (motive := fun z => v = z → B) f g v rfl = g w e := by
  subst v
  rfl

def erase {V : Type} {p : Prop} (f : V → B) (v : Verdict V p) : Option B :=
  match v with
  | .yes a => some (f a)
  | .no _ => none

def picture {l : Tiles} {R : Zone} {p : Prop} (v : Verdict (Canvas l R) p) :=
  erase Canvas.data v
def drawing {l : Tiles} {w h : ℝ} {p : Prop} (v : Verdict (Plan l w h) p) :=
  erase (fun a => a.output.data) v

theorem Has.verdict {p : I → Prop} {V : I → Type} {f : ∀ i, V i → B}
    {v : ∀ i, Verdict (V i) (p i)} {x : I → X}
    (h : Has c fun i => erase (f i) (v i))
    (a : ∀ {J : Type} (j : J → I) (z : ∀ i, V (j i)), (∀ i, v (j i) = .yes (z i)) →
      Has (c.pull j) (fun i => f (j i) (z i)) → Has (c.pull j) (fun i => x (j i)))
    (b : ∀ {J : Type} (j : J → I) (e : ∀ i, p (j i)), (∀ i, v (j i) = .no (e i)) →
      Has (c.pull j) (fun i => x (j i))) : Has c x := by
  let J := {r : Σ i, V i // v r.1 = .yes r.2}
  let K := {i : I // ∃ e : p i, v i = .no e}
  let l (j : J) := j.1.1
  let r (j : K) := j.1
  apply h.isSome.cases l r
  · intro i e
    cases t : v i with
    | yes z => exact ⟨⟨⟨i,z⟩,t⟩,rfl⟩
    | no _ => simp [t,erase] at e
  · intro i e
    cases t : v i with
    | yes _ => simp [t,erase] at e
    | no u => exact ⟨⟨i,u,t⟩,rfl⟩
  · refine a l (fun i => i.1.2) (fun i => i.2) ((h.pull l).get ?_)
    intro i
    rw [show v (l i) = .yes i.1.2 from i.2]
    rfl
  · exact b r (fun i => i.2.choose) (fun i => i.2.choose_spec)

theorem Has.option {v : I → Option B} {x : I → X} (h : Has c v)
    (a : ∀ {J : Type} (j : J → I) (z : J → B), (∀ i, v (j i) = Option.some (z i)) →
      Has (c.pull j) z → Has (c.pull j) (fun i => x (j i)))
    (b : ∀ {J : Type} (j : J → I), (∀ i, v (j i) = none) → Has (c.pull j) (fun i => x (j i))) :
    Has c x := by
  let J := {r : I × B // v r.1 = Option.some r.2}
  let K := {i : I // v i = none}
  let l (j : J) := j.1.1
  let r (j : K) := j.1
  apply h.isSome.cases l r
  · intro i e
    cases t : v i with
    | some z => exact ⟨⟨(i,z),t⟩,rfl⟩
    | none => simp [t] at e
  · intro i e
    exact ⟨⟨i,by simpa using e⟩,rfl⟩
  · exact a l (fun i => i.1.2) (fun i => i.2) ((h.pull l).get fun i => i.2)
  · exact b r (fun i => i.2)

theorem Has.query {P : I → Tiles} {b : I → Bool} {D z : I → ℝ}
    (a : ∀ i, Cursor (P i) (b i) (D i)) (h : ∀ i, z i ≤ D i)
    (l : Has c P) (d : Has c b) (s : Has c fun i => (a i).rest)
    (x : Has c fun i => (a i).x) (t : Has c z)
    (n : Bound c (fun i => ((a i).get (z i) (h i)).visits)) :
    Has c fun i => let q := (a i).get (z i) (h i)
                   (q.val,q.next.rest,q.next.x) := by
  apply d.ifTrue
  · have e : Size (c.on fun i => b i = true) (fun i => P i.1) := n.res.le fun i => by
      simp [Cursor.get,i.2]
    apply ((l.res.block e t.res).pair (s.pair x).res).congr
    intro i
    simp [Cursor.get,i.2]
  · let J := {i // b i = false}
    let j (i : J) : Read := ⟨c.g i.1,(a i.1).rest,z i.1,(a i.1).sorted i.2⟩
    have e : Bound (c.on fun i => b i = false) (fun i => Read.arg.w (j i)) := n.res.le fun i => by
      simp [Cursor.get,i.2,j,Read.arg,Read.work]
    have v := Read.reads.use j (s.pair t).res e
    have w := x.res.add v.fst
    apply (w.pair (v.snd.pair w)).congr
    intro i
    simp [Cursor.get,i.2,j,Read.val,Read.work]

end Universal.RAM
