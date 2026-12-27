import Universal.RAM.Breaks

/-! # Computing the turn -/

noncomputable section
namespace Universal.RAM
open Alg

variable {I A : Type} {c : Ctx I A} {s : I → Tiles} {L z : I → ℝ}

def readTurn {l : Tiles} {a b : ℝ} (f : Turn l a b) := (f.a,f.b)

def firstPoints (g : Config) (l : Tiles) (a b : ℝ) (e : b < a)
    (h : excess l b ≤ (a-b)^2/2) : Points :=
  ⟨g,l,a,a-b,excess l a,(initial l a (a-b) (sub_pos.mpr e) (by
    rw [integral,sub_sub_cancel]; linarith only [h,excess_nn l a])).val⟩

theorem Has.bisection (l : Has c s) (n : Size c s) (u : Has c L) (b : Has c z)
    (e : ∀ i, z i < L i) (h : ∀ i, Universal.excess (s i) (z i) ≤ (L i-z i)^2/2) :
    Has c fun i => readTurn (Alg.turn (s i) (L i) (z i) (e i) (h i)) := by
  let v (i : I) := Alg.parts (s i) fun t => L i-t.h ≤ 0
  let d := c.each L s
  have p : Has c (fun i => ((v i).yes,(v i).no)) :=
    l.parts n u (fun i t => L i-t.h ≤ 0) ((d.input.fst.sub d.input.snd.h).le d.zero)
  obtain ⟨ny,nn⟩ := n.parts fun i => (v i).perm
  have w := p.fst.width ny
  have q := (p.fst.area ny).sub (w.mul u)
  have a := u.sub b
  let t := (c.each (fun i => (L i,L i-z i)) (fun i => (v i).no)).input
  have r := p.snd.parts nn (u.pair a) (fun i x => L i-x.h < L i-z i)
    ((t.fst.fst.sub t.snd.h).lt t.fst.snd)
  let j (i : I) := firstPoints (c.g i) (s i) (L i) (z i) (e i) (h i)
  have g : Has c (fun i => (j i).arg) :=
    r.fst.pair (u.pair ((l.excess n u).pair (c.zero.pair (a.pair (w.pair q)))))
  have t' : Size c (fun i => (j i).s.l) := nn.le fun i => List.length_filter_le _ _
  have m := Points.search.use j g t'.len
  let y (i : I) := ((j i).val.1+(j i).val.2)/2
  have hv : Has c y := (m.fst.add m.snd).div c.two
  let k := (c.each (fun i => (L i,y i)) s).input
  exact l.parts n (u.pair hv) (fun i x => L i-x.h < y i)
    ((k.fst.fst.sub k.snd.h).lt k.fst.snd)

end Universal.RAM
