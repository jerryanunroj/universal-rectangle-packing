import Universal.RAM.Select

/-! # Median partitions, including equal keys -/

noncomputable section
namespace Universal.RAM
open Alg

abbrev Divided := ℝ × Tiles × Tiles × Tiles

def readHalves {k : Tile → ℝ} {s : Tiles} (v : Halves k s) : Divided := (v.x,v.a,v.e,v.b)
def byHeight (z : ℝ) (p : Tile) := z-p.h

variable {I A : Type} {c : Ctx I A} {s : I → Tiles} {z : I → ℝ}

theorem Has.halves (l : Has c s) (b : Size c s) (u : Has c z) (h : ∀ i, 0 < (s i).length) :
    Has c fun i => readHalves (Alg.halves (byHeight (z i)) (s i) (h i)) := by
  let k := fun i => byHeight (z i)
  let r (i : I) := (s i).map (k i)
  let e := (c.each z s).input
  have a : Has c r := u.map l b k (e.fst.sub e.snd.h)
  have n : Size c r := b.map k
  have hi (i : I) : (r i).length/2 < (r i).length := by
    have := h i
    simp only [r,List.length_map]
    omega
  let m (i : I) := (Alg.rank (r i) ((r i).length/2) (hi i)).val
  have t : Has c m := a.rank n (a.midIndex n) hi
  let d (i : I) := (z i,m i)
  let f (i : I) (p : Tile) := k i p < m i
  let w (i : I) := (Alg.parts (s i) (f i)).no
  let e₁ := (c.each d s).input
  have u₁ := l.parts b (u.pair t) f ((e₁.fst.fst.sub e₁.snd.h).lt e₁.fst.snd)
  have b' : Size c w := b.le fun _ => List.length_filter_le _ _
  let e₂ := (c.each d w).input
  have u₂ := u₁.snd.parts b' (u.pair t) (fun i p => ¬m i < k i p)
    (e₂.fst.snd.lt (e₂.fst.fst.sub e₂.snd.h)).not
  exact t.pair (u₁.fst.pair u₂)

theorem Has.negative (l : Has c s) (b : Size c s) (h : ∀ i, 0 < (s i).length) :
    Has c fun i => readHalves (Alg.halves (fun p => -p.h) (s i) (h i)) := by
  have eq : byHeight 0 = (fun p => -p.h) := by funext; simp [byHeight]
  rw [← eq]
  exact l.halves b c.zero h

theorem Size.three {k : I → Tile → ℝ} (b : Size c s) (f : ∀ i, Halves (k i) (s i)) :
    Size c (fun i => (f i).a) ∧ Size c (fun i => (f i).e) ∧ Size c (fun i => (f i).b) := by
  have e (i : I) := (f i).perm.length_eq
  simp only [List.length_append] at e
  refine ⟨b.le ?_,b.le ?_,b.le ?_⟩ <;> intro i <;> have := e i <;> omega

theorem Size.parts {t r : I → Tiles} (b : Size c s) (e : ∀ i, (t i ++ r i).Perm (s i)) :
    Size c t ∧ Size c r := by
  have h (i : I) := (e i).length_eq
  simp only [List.length_append] at h
  exact ⟨b.le fun i => by have := h i;omega,b.le fun i => by have := h i;omega⟩

end Universal.RAM
