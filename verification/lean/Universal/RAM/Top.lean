import Universal.RAM.Plans

/-! # Picking a maximum or minimum without sorting -/

noncomputable section
namespace Universal.RAM
open Alg

def readTop {k : Tile → ℝ} {l : Tiles} (a : Top k l) := (a.p,a.r)

namespace Best
abbrev I := Config × Tile × Tiles
def c : Ctx I (Tile × Tiles) := ⟨Prod.fst,Prod.snd,fun i => i.2.2.length⟩
def d : Ctx (Config × Tile × Tile × Tiles) (Tile × Tile × Tiles) :=
  ⟨Prod.fst,Prod.snd,fun _ => 0⟩

def val (k : Tile → ℝ) (i : I) := readTop (top k (i.2.1 :: i.2.2) (by simp))

def accept (k : Tile → ℝ) (p : Tile) (r : Tile × Tiles) :=
  if k r.1 ≤ k p then (p,r.1 :: r.2) else (r.1,p :: r.2)

theorem accept_eq (k : Tile → ℝ) (g : Config) (a b : Tile) (r : Tiles) :
    accept k a (val k (g,b,r)) = val k (g,a,b :: r) := by
  simp only [accept,val,readTop]
  rw [Alg.top.eq_def k (a :: b :: r) (by simp)]
  dsimp only
  split <;> rename_i h <;> simp only [h,ite_true,ite_false]

theorem best (k : Tile → ℝ)
    (cost : ∀ p, Has d p → Has d fun i => k (p i)) : Has c (val k) := by
  have a := d.input.fst
  have b := d.input.snd.fst
  have r := d.input.snd.snd
  have code : Has d fun i => accept k i.2.1 i.2.2 :=
    ((cost _ b).le (cost _ a)).ite (a.pair (b.cons r)) (b.pair (a.cons r))
  apply recursive (fun _ => 0) 2 (code.inl (D := Tile × Tiles))
  let e := c.reweight fun _ => 0
  have s : Has e fun i => i.2.2 := e.input.snd
  apply Makes.list s
  · refine e.input.res.inl.makes ?_
    rintro ⟨⟨g,a,_|⟨b,t⟩⟩,h⟩
    · exact .stop rfl (by omega)
    · contradiction
  · have p := (s.res (p := fun i => i.2.2 ≠ [])).head (fun i => i.2)
    refine (e.input.fst.res.pair (p.pair s.tail.res)).inr.makes ?_
    rintro ⟨⟨g,a,_|⟨b,t⟩⟩,h⟩
    · exact (h rfl).elim
    exact .back (g,b,t) (g,a,val k (g,b,t)) rfl (congrArg Sum.inl (accept_eq k g a b t))
      rfl rfl (by simp [c,d];omega)

end Best

theorem Has.best {I A : Type} {c : Ctx I A} {l : I → Tiles} (a : Has c l) (n : Size c l)
    (k : Tile → ℝ) (cost : ∀ p, Has Best.d p → Has Best.d fun i => k (p i))
    (h : ∀ i, l i ≠ []) :
    Has c fun i => readTop (Alg.top k (l i) (h i)) := by
  have j := (a.head h).pair a.tail
  apply ((Best.best k cost).use (fun i => (c.g i,(l i).head (h i),(l i).tail))
    j n.tail.len).congr
  intro i
  suffices ∀ (t v : Tiles) (ht : t ≠ []) (hv : v ≠ []), t = v →
      readTop (Alg.top k t ht) = readTop (Alg.top k v hv) from
    this _ _ (List.cons_ne_nil _ _) (h i) (List.cons_head_tail (h i))
  rintro _ _ _ _ rfl
  rfl

end Universal.RAM
