import Universal.RAM.Line

/-! # Drawing operations

Keeping the length estimate beside the program makes the cost of
copies and coordinate changes explicit. -/

noncomputable section
namespace Universal.RAM
open Alg
variable {I J A : Type} {c : Ctx I A} {s t : I → Plot} {x y : I → ℝ}
  {l : I → Tiles} {p : I → Tile}

structure Draw (c : Ctx I A) (s : I → Plot) : Prop where
  has : Has c s
  len : Size c s

theorem Draw.congr (a : Draw c s) (e : ∀ i, s i = t i) : Draw c t := funext e ▸ a
theorem Draw.of_eq (e : ∀ i, s i = t i) (a : Draw c t) : Draw c s := funext e ▸ a
theorem Draw.pull (a : Draw c s) (f : J → I) : Draw (c.pull f) fun j => s (f j) :=
  ⟨a.has.pull _,a.len.pull _⟩
theorem Draw.res (a : Draw c s) {q : I → Prop} : Draw (c.on q) fun j => s j.1 :=
  a.pull _
theorem Draw.cat (a : Draw c s) (b : Draw c t) : Draw c fun i => s i ++ t i :=
  ⟨a.has.cat b.has a.len,a.len.cat b.len⟩
theorem Draw.nil (c : Ctx I A) : Draw c fun _ => [] := ⟨c.nil,c.nil_size⟩
theorem Has.atPoint (a : Has c p) (u : Has c x) (v : Has c y) :
    Draw c (fun i => [Place.mk (p i) (x i) (y i)]) :=
  ⟨(a.put u v).single,c.one_size _⟩
theorem Has.origin (a : Has c p) : Draw c (fun i => [Place.mk (p i) 0 0]) :=
  a.atPoint c.zero c.zero
theorem Has.negativeR (a : Has c x) : Has c (fun i => -x i) :=
  (c.zero.sub a).congr fun _ => zero_sub _

def shift (s : Plot) (x y : ℝ) : Plot := s.map (fun z => z.move x y)
def rotate (s : Plot) : Plot := s.map Place.swap
def flipBoth (s : Plot) (x y : ℝ) : Plot := s.map (fun z => z.reflect x y)
def invert (s : Plot) (y : ℝ) : Plot := s.map (fun z => z.invert y)

theorem Draw.move (a : Draw c s) (u : Has c x) (v : Has c y) :
    Draw c fun i => shift (s i) (x i) (y i) := by
  let d := (c.each (fun i => (x i,y i)) s).input
  exact ⟨(u.pair v).map a.has a.len (fun i z => z.move (x i) (y i))
    (d.snd.toTile.put (d.snd.x.add d.fst.fst) (d.snd.y.add d.fst.snd)),a.len.map _⟩

theorem Draw.swap (a : Draw c s) : Draw c fun i => rotate (s i) := by
  let d := (c.each (fun _ => ()) s).input.snd
  exact ⟨a.has.simple a.len Place.swap (d.toTile.turn.put d.y d.x),a.len.map _⟩

theorem Draw.reflect (a : Draw c s) (u : Has c x) (v : Has c y) :
    Draw c fun i => flipBoth (s i) (x i) (y i) := by
  let d := (c.each (fun i => (x i,y i)) s).input
  exact ⟨(u.pair v).map a.has a.len (fun i z => z.reflect (x i) (y i))
    (d.snd.toTile.put ((d.fst.fst.sub d.snd.x).sub d.snd.toTile.w)
      ((d.fst.snd.sub d.snd.y).sub d.snd.toTile.h)),a.len.map _⟩

theorem Draw.invert (a : Draw c s) (v : Has c y) :
    Draw c fun i => RAM.invert (s i) (y i) := by
  let d := (c.each y s).input
  exact ⟨v.map a.has a.len (fun i z => z.invert (y i))
    (d.snd.toTile.put d.snd.x ((d.fst.sub d.snd.y).sub d.snd.toTile.h)),a.len.map _⟩

def side (s t : Plot) (x : ℝ) := s ++ shift t x 0
def above (s t : Plot) (y : ℝ) := rotate (side (rotate s) (rotate t) y)
def row (l : Tiles) := positions (l.map unchanged) 0 0
def stack (l : Tiles) := rotate (row (flat l))

theorem Draw.side (a : Draw c s) (b : Draw c t) (u : Has c x) :
    Draw c fun i => RAM.side (s i) (t i) (x i) := a.cat (b.move u c.zero)

theorem Draw.above (a : Draw c s) (b : Draw c t) (u : Has c x) :
    Draw c fun i => RAM.above (s i) (t i) (x i) := (a.swap.side b.swap u).swap

theorem Has.draw {r : I → Items} (a : Has c r) (n : Size c r) (u : Has c x) (v : Has c y) :
    Draw c fun i => RAM.positions (r i) (x i) (y i) :=
  ⟨a.positions n u v,n.le fun _ => (positions_len ..).le⟩

theorem Has.row (a : Has c l) (n : Size c l) : Draw c fun i => RAM.row (l i) :=
  (a.pad n).draw (n.map _) c.zero c.zero

theorem Has.stack (a : Has c l) (n : Size c l) : Draw c fun i => RAM.stack (l i) :=
  ((a.flat n).row n.flat).swap

theorem Draw.ofPlan {w h : I → ℝ} {q : ∀ i, Plan (l i) (w i) (h i)}
    (a : Has c fun i => (q i).output.data) (n : Size c l) :
    Draw c fun i => (q i).output.data := ⟨a,n.le fun _ => (Canvas.length _).le⟩

theorem Draw.ofCanvas {R : I → Zone} {q : ∀ i, Canvas (l i) (R i)}
    (a : Has c fun i => (q i).data) (n : Size c l) :
    Draw c fun i => (q i).data := ⟨a,n.le fun _ => (Canvas.length _).le⟩

section Formula
variable {l k : Tiles} {w h u v : ℝ} {a : Plan l w h}

theorem row_eq (hw : width l ≤ w) (hh : ∀ p ∈ l, p.h ≤ h) :
    (Plan.row hw hh).output.data = row l :=
  line_data _ _ _ _ (by rw [pads_unchanged]; exact hh)

theorem stack_eq (hw : ∀ p ∈ l, p.w ≤ w) (hh : height l ≤ h) :
    (Plan.stack hw hh).output.data = stack l := by
  have hx : width (flat l) ≤ h := by simpa
  have hy : ∀ p ∈ flat l, p.h ≤ w := fun p hp => hw _ (mem_flat.mp hp)
  exact congrArg rotate (row_eq hx hy)

end Formula
end Universal.RAM
