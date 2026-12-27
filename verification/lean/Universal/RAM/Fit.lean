import Universal.RAM.Gap

/-! # Placing a selected list -/

noncomputable section
namespace Universal.RAM
open Alg

section
variable {M : Model} {n : ℕ} {L b u d : ℝ} {l : Tiles} (eq : L = d^2)
    (g : Gap b u d) (len : l.length ≤ n) (f : Few l) (h : Small b u l)
    (m : Mode b u d l) (sel : Selected L l)

theorem fit_le (a : area l ≤ 3*L/2) :
    (fitPick M n l L eq g len f h m sel).val.output.data =
      (gapStrip M n l g len f h m (by rwa [← eq])).val.output.data := by
  rw [fitPick,dite_eq_left a]

theorem fit_one (a : ¬area l ≤ 3*L/2) {p : Tile} (e : l = [p]) :
    (fitPick M n l L eq g len f h m sel).val.output.data = [Place.mk p 0 0] := by
  subst l
  rw [fitPick,dite_eq_right a]
  rfl

theorem fit_pair (a : ¬area l ≤ 3*L/2) {p q : Tile} (e : l = [p,q])
    (hs : Small b u [p,q]) (mo : Mode b u d [p,q]) (x : p.area < d^2) (y : q.area < d^2) :
    (fitPick M n l L eq g len f h m sel).val.output.data =
      (Alg.pair g hs mo x y).output.data := by
  subst l
  rw [fitPick,dite_eq_right a]
end

theorem Ctx.three {I A : Type} (c : Ctx I A) : Has c fun _ => (3:ℝ) := by simpa using c.r 3

theorem Has.fitPick {I A : Type} {c : Ctx I A} {l : I → Tiles} {b u d L : I → ℝ}
    (k : Scale c) (s : Has c l) (w : Has c b) (t : Has c u) (r : Has c L)
    (eq : ∀ i, L i = d i^2)
    (g : ∀ i, Gap (b i) (u i) (d i)) (n : ∀ i, (l i).length ≤ (c.g i).n)
    (f : ∀ i, Few (l i)) (h : ∀ i, Small (b i) (u i) (l i))
    (m : ∀ i, Mode (b i) (u i) (d i) (l i))
    (sel : ∀ i, Selected (L i) (l i)) :
    Has c fun i => (Alg.fitPick (c.g i).m (c.g i).n (l i) (L i) (eq i) (g i) (n i) (f i)
      (h i) (m i) (sel i)).val.output.data := by
  have p := (s.area (k.size n)).le ((c.three.mul r).div c.two)
  apply p.byTest
  · intro J j e
    have a (i : J) : Universal.area (l (j i)) ≤ 3*d (j i)^2/2 := by
      rw [← eq]; exact e i
    apply (Has.gapStrip (k.pull j) (s.pull j) (w.pull j) (t.pull j)
      (fun i => g (j i)) (fun i => n (j i)) (fun i => f (j i))
      (fun i => h (j i)) (fun i => m (j i)) a).congr
    intro i
    exact (fit_le _ _ _ _ _ _ _ (e i)).symm
  intro J j e
  let K := {z : J × Tile // l (j z.1) = [z.2]}
  let N := {z : J × Tile × Tile //
    l (j z.1) = [z.2.1,z.2.2] ∧ z.2.1.area < L (j z.1) ∧ z.2.2.area < L (j z.1)}
  let a (i : K) := i.1.1
  let z (i : N) := i.1.1
  apply (s.tail.empty.pull j).cases a z
  · intro i t
    rcases sel (j i) with ⟨p,h⟩|⟨p,q,h,_⟩|h
    · exact ⟨⟨(i,p),h⟩,rfl⟩
    · simp [h] at t
    · exact (e i h).elim
  · intro i t
    rcases sel (j i) with ⟨p,h⟩|⟨p,q,h⟩|h
    · simp [h] at t
    · exact ⟨⟨(i,p,q),h⟩,rfl⟩
    · exact (e i h).elim
  · have x : Has ((c.pull j).pull a) (fun i => i.1.2) :=
      ((s.pull j).pull a).headOf fun i => ⟨[],i.2⟩
    exact x.origin.has.congr fun i => (fit_one _ _ _ _ _ _ _ (e _) i.2).symm
  · let v := j ∘ z
    have xy : Has (c.pull v) (fun i => [i.1.2.1,i.1.2.2]) :=
      (s.pull v).congr fun i => i.2.1
    have hs (i : N) : Small (b (v i)) (u (v i)) [i.1.2.1,i.1.2.2] :=
      i.2.1 ▸ h (j i.1.1)
    have ms (i : N) : Mode (b (v i)) (u (v i)) (d (v i)) [i.1.2.1,i.1.2.2] :=
      i.2.1 ▸ m (j i.1.1)
    apply (xy.first.gapPair xy.rest.first (w.pull v) (t.pull v) (fun i => g (v i))
      hs ms (fun i => i.2.2.1.trans_eq (eq _)) (fun i => i.2.2.2.trans_eq (eq _))).congr
    intro i
    exact (fit_pair _ _ _ _ _ _ _ (e _) i.2.1 _ _ _ _).symm

end Universal.RAM
