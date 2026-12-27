import Universal.RAM.Removal

/-! # Coordinates of elementary plans

A turn is made only when its linear-time test succeeds. The default
return outside this domain facilitates composition of the programs. -/

noncomputable section
namespace Universal.RAM
open Alg

section
variable {l k : Tiles} {p : Tile} {w h u v : ℝ}
theorem swap_eq (a : Plan l w h) : a.swap.output.data = rotate a.output.data := rfl
theorem mono_eq (a : Plan l w h) (x : w ≤ u) (y : h ≤ v) :
    (a.mono x y).output.data = a.output.data := rfl
theorem perm_eq (a : Plan l w h) (e : l.Perm k) : (a.perm e).output.data = a.output.data := rfl
theorem place_eq (a : Plan l w h) (x y : ℝ) :
    (a.atPos x y).data = shift a.output.data x y := rfl
theorem origin_eq (x : p.w ≤ w) (y : p.h ≤ h) :
    (Plan.one x y).output.data = [Place.mk p 0 0] := rfl
theorem turned_eq (x : ∀ p ∈ l, p.h ≤ w) (y : width l ≤ h) :
    (turned x y).output.data = rotate (row l) := congrArg rotate (row_eq y x)
theorem side_eq (a : Plan l u h) (b : Plan k v h) (x : 0 ≤ u) (y : 0 ≤ v) (z : u+v ≤ w) :
    (a.side b x y z).output.data = side a.output.data b.output.data u := rfl
theorem above_eq (a : Plan l w u) (b : Plan k w v) (x : 0 ≤ u) (y : 0 ≤ v) (z : u+v ≤ h) :
    (a.above b x y z).output.data = above a.output.data b.output.data u := rfl

def partition (l : Tiles) (L m : ℝ) : Tiles × Tiles :=
  if h : m < L ∧ excess l m ≤ (L-m)^2/2 then readTurn (Alg.turn l L m h.1 h.2) else ([],[])

theorem turn_a {m L : ℝ} (x : m < L) (y : excess l m ≤ (L-m)^2/2) :
    (Alg.turn l L m x y).a = (partition l L m).1 := by
  rw [partition,dite_eq_left (And.intro x y)]
  rfl
theorem turn_b {m L : ℝ} (x : m < L) (y : excess l m ≤ (L-m)^2/2) :
    (Alg.turn l L m x y).b = (partition l L m).2 := by
  rw [partition,dite_eq_left (And.intro x y)]
  rfl
end

variable {I A : Type} {c : Ctx I A} {l : I → Tiles} {L m D : I → ℝ}

theorem Has.partition (s : Has c l) (n : Size c l) (u : Has c L) (v : Has c m) :
    Has c fun i => RAM.partition (l i) (L i) (m i) := by
  apply ((v.lt u).both ((s.excess n v).le ((u.sub v).sq.div c.two))).byTest
  · intro J j e
    apply ((s.pull j).bisection (n.pull j) (u.pull j) (v.pull j)
      (fun i => (e i).1) (fun i => (e i).2)).congr
    intro i
    rw [RAM.partition,dite_eq_left (e i)]
  · intro J j e
    exact ((c.nil.pair c.nil).pull j).congr fun i => by rw [RAM.partition,dite_eq_right (e i)]

theorem Size.partition (s : Size c l) (L m : I → ℝ) :
    Size c (fun i => (RAM.partition (l i) (L i) (m i)).1) ∧
    Size c (fun i => (RAM.partition (l i) (L i) (m i)).2) := by
  have h (i : I) : (RAM.partition (l i) (L i) (m i)).1.length+
      (RAM.partition (l i) (L i) (m i)).2.length ≤ (l i).length := by
    unfold RAM.partition
    split
    · rename_i e
      rw [← List.length_append]
      exact (Alg.turn _ _ _ e.1 e.2).perm.length_eq.le
    · exact Nat.zero_le _
  exact ⟨s.le fun i => by have := h i;omega,s.le fun i => by have := h i;omega⟩

theorem Has.turnBox (k : Scale c) (p : Has c l) (x : Has c L) (y : Has c m)
    (len : ∀ i, (l i).length ≤ (c.g i).n) (hm : ∀ i, m i < L i) (hm0 : ∀ i, 0 ≤ m i)
    (h : ∀ i, Universal.excess (l i) (m i) ≤ (L i-m i)^2/2)
    (hh : ∀ i, ∀ q ∈ l i, q.h ≤ D i) (hw : ∀ i, Universal.width (l i) ≤ D i) :
    Has c fun i => (Alg.turnBox (c.g i).m (c.g i).n (l i) (L i) (D i) (m i)
      (len i) (hm i) (hm0 i) (h i) (hh i) (hw i)).val.output.data := by
  have n := k.size len
  have v := p.partition n x y
  obtain ⟨na,nb⟩ := n.partition L m
  simp only [Alg.turnBox,perm_eq,side_eq,row_eq,turned_eq,turn_a,turn_b]
  exact ((v.fst.row na).side (v.snd.row nb).swap (v.fst.width na)).has

end Universal.RAM
