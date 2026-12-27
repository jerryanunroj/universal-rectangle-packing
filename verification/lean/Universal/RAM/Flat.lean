import Universal.RAM.Branches

/-! # Flat shelf operations -/

noncomputable section
namespace Universal.RAM
open Alg
variable {I A : Type} {c : Ctx I A} {P T a t r : I → Tiles} {S F : I → Tile}
  {B D : I → ℝ}

theorem Has.eta (p : Has c P) (n : Size c P) (s : Has c S) (f : Has c F)
    (x : Has c B) (y : Has c D) :
    Has c fun i => Universal.eta (P i) (S i) (F i) (B i) (D i) :=
  ((c.one.sub ((p.width n).mul s.h)).sub (f.h.mul f.w)).sub
    ((x.sub s.h).mul ((y.sub f.w).sub s.h))

theorem Has.roundFlat {bottom : ∀ i, Plan (a i) (B i - Universal.width (P i)) (S i).h}
    (k : Scale c) (p : Has c P) (s : Has c S) (f : Has c F)
    (x : Has c B) (y : Has c D) (l : Has c r) (bot : Draw c fun i => (bottom i).output.data)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) (B i) (D i) (c.g i).n)
    (pm : ∀ i, (a i ++ F i :: r i).Perm (S i :: T i))
    (h : ∀ i, Universal.eta (P i) (S i) (F i) (B i) (D i) + ε ≤ Universal.area (a i)) :
    Has c fun i => (Trial.roundFlat (g i) (u i) (pm i) (bottom i) (h i)).val.output.data := by
  have np : Size c P := k.size fun i => by have := (u i).lengths (pm i);omega
  have nr : Size c r := k.size fun i => by have := (u i).lengths (pm i);omega
  have ok (i : I) (q) (hq : q ∈ P i) : Alg.Size 1 false q :=
    ⟨((u i).ordered q hq).trans ((u i).row q hq).2,((u i).row q hq).2,by simp⟩
  have cap (i : I) : (F i).w ≤ 1 := by
    have w := (u i).tail (F i) (u i).lead.mem
    exact w.1.trans (w.2.trans (u i).side)
  have ok' (i : I) (q) (hq : q ∈ Universal.flat (r i)) : Alg.Size (F i).w false q := by
    have w := (u i).rest (pm i) _ (mem_flat.mp hq)
    exact ⟨w.2.1.trans (u i).side,w.2.2,by simp⟩
  let a (i : I) := Alg.batch (g i) false 1 le_rfl (P i) (ok i)
  let b (i : I) := Alg.batch (g i) false (F i).w (cap i) (Universal.flat (r i)) (ok' i)
  have ha : Has c fun i => (a i).data := p.batch np c.one (c.flag false) g (fun _ => le_rfl) ok k.b
  have hb : Has c fun i => (b i).data := (l.flat nr).batch nr.flat f.w (c.flag false) g cap ok' k.b
  have na : Size c fun i => (a i).data := np.le fun i => (a i).length_eq.le
  have nb : Size c fun i => (b i).data := nr.flat.le fun i => (b i).length_eq.le
  have stand := ha.toPads na
  have m := na.map (fun _ => Item.q)
  simp only [Trial.roundFlat]
  apply dispatchNo (fun _ => Canvas.data) (fun _ => display)
  · refine stand.sweep m f.turn.unchanged hb nb (c.flag false) x y s.h ?_ ?_ ?_ (by simp)
  · intro J j z e d
    have q : Size c (fun i => raw (Alg.unchanged (F i).turn :: (b i).data)) :=
      (nb.cons (fun i => Alg.unchanged (F i).turn)).map (fun _ => Item.p)
    have top := Draw.ofCanvas (q := z) d (q.pull j)
    have row := ha.draw na c.zero c.zero
    have v := (row.side bot (stand.width m)).pull j
    simp only [display,base_eq,replace_eq,assemble_eq,tierSorted_eq]
    exact (v.cat top).orient (x.pull j)

theorem Has.solidFlat
    {bottom : ∀ i, Plan (a i ++ t i) (B i - Universal.width (P i)) (S i).h}
    (k : Scale c) (p : Has c P) (s : Has c S) (f : Has c F)
    (x : Has c B) (y : Has c D) (l : Has c r) (bot : Draw c fun i => (bottom i).output.data)
    (u : ∀ i, Trial (P i) (S i) (T i) (F i) (B i) (D i) (c.g i).n)
    (pm : ∀ i, (a i ++ t i ++ F i :: r i).Perm (S i :: T i))
    (h : ∀ i, Small (B i-Universal.width (P i)) (S i).h (a i ++ t i))
    (sol : ∀ i, Solid (r i)) (thin : ∀ i, ∀ q ∈ t i, Thin q) :
    Has c fun i => drawing (Alg.solidFlat (c.g i).m (u i) (pm i) (h i) (bottom i)
      (sol i) (thin i)).val := by
  have few (i : I) : Few (r i) := count_solid (sol i)
    (fun q hq => ((u i).rest (pm i) q hq).1)
    (by linarith only [(u i).budget' (pm i),area_nn (P i),area_nn (a i ++ t i),(F i).ap])
  have n : Size c r := (c.const limit).le few
  have z := (l.flat n).sortHeights fun i => (List.length_map _).trans_le (few i)
  simp only [Alg.solidFlat]
  apply dispatch (fun _ => display) (fun _ => drawing)
  · exact Has.exactTest k p x y s f.turn z bot _ _ _ _ _ _ _ _ _
  · intro J j o e a
    exact a.some
  · intro J j err eq
    exact (c.pull j).none

end Universal.RAM
