import Universal.RAM.Strips

/-! # Assembling positions on the two bases -/

noncomputable section
namespace Universal.RAM
open Alg

def orient (b : ℝ) (s : Plot) := if b = W then s else rotate s

theorem base_eq {l : Tiles} {b d : ℝ} (h : Base b d) (p : Plan l b d) :
    (Plan.base h p).output.data = orient b p.output.data := by
  unfold Plan.base orient
  split <;> rfl

theorem assemble_eq {P Q a l : Tiles} {B D u : ℝ} {test : ℝ → Prop}
    (bot : Canvas l (Tier P 1 test))
    (s : Canvas Q (Free P B D u)) (g : Plan a (B-width P) u)
    (hp : width P ≤ B) (hd : 1 ≤ D) (hu : 0 ≤ u) (hud : u ≤ D)
    (query : ∀ p ∈ s.data, test p.y) :
    (assembleAt bot s g hp hd hu hud query).output.data =
      side bot.data g.output.data (width P) ++ s.data := rfl

def together (P : Tiles) (b : ℝ) (gap top : Plot) :=
  orient b (side (row (bands P (top.map Place.y)).data) gap (width P) ++ top)

variable {I A : Type} {c : Ctx I A} {P : I → Tiles} {B : I → ℝ} {s z : I → Plot}

theorem Draw.orient (p : Draw c s) (x : Has c B) : Has c fun i => RAM.orient (B i) (s i) :=
  (x.eq c.W).ite p.has p.swap.has

theorem Draw.assemble (p : Has c P) (np : Size c P) (b : Has c B)
    (a : Draw c z) (t : Draw c s) (k : ℕ) (h : ∀ i, (s i).length ≤ k) :
    Has c fun i => together (P i) (B i) (z i) (s i) := by
  have e := t.has.simple t.len Place.y (c.each _ s).input.snd.y
  have r := p.bands np e k fun i => (List.length_map _).trans_le (h i)
  exact (((r.row (np.bands _)).side a (p.width np)).cat t).orient b

end Universal.RAM
