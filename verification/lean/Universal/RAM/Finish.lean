import Universal.RAM.Stacks

/-! # Long-base placement

The subprograms need neither the set of marks nor its measure.
Both quantities disappear when projecting to the list of positions. -/

noncomputable section
namespace Universal.RAM
open Alg

section
variable {A B : Tiles} {g x y L : ℝ}
theorem alloc_low (hg : 0 ≤ g) (hA : Plan A L (g/2)) (hB : Plan B L g) (hxy : 2*g ≤ x+y) :
    (allocate hg hA hB hxy).low.output.data = (assign g x y hA.output.data hB.output.data).1 :=
  congrArg Prod.fst (alloc_eq hg hA hB hxy)
theorem alloc_high (hg : 0 ≤ g) (hA : Plan A L (g/2)) (hB : Plan B L g) (hxy : 2*g ≤ x+y) :
    (allocate hg hA hB hxy).high.output.data = (assign g x y hA.output.data hB.output.data).2 :=
  congrArg Prod.snd (alloc_eq hg hA hB hxy)
end

variable {I X : Type} {c : Ctx I X} {P N R G T A B : I → Tiles}
    {S F : I → Tile} {a L d : I → ℝ}

section
variable {Z : I → ℝ}
theorem Draw.opposing {low : ∀ i, Plan (G i) (L i) (H-Universal.width (R i))}
    (sc : Scale c) (b : Has c R) (t : Has c N) (z : Has c fun i => Z i+a i)
    (bot : Draw c fun i => (low i).output.data)
    (sub : ∀ i x, Universal.block (R i) x ≤ Universal.block (P i) x)
    (ha : ∀ i, span (P i) (N i) (Z i) < a i)
    (sm : ∀ i, ∀ p ∈ N i, span (P i) (N i) (Z i) < p.w ∧ p.w ≤ Z i)
    (left : ∀ i, ∀ p ∈ N i, L i + p.w ≤ Z i+a i)
    (hw : ∀ i, ∀ p ∈ R i, p.h ≤ Z i+a i) (hh : ∀ i, Universal.width (R i) ≤ H)
    (hl : ∀ i, L i ≤ Z i+a i) (hs : ∀ i, Few (N i))
    (hn : ∀ i, (N i).length ≤ (c.g i).n) (hr : ∀ i, (R i).length ≤ (c.g i).n) :
    Draw c fun i => (Alg.opposing (c.g i).m (c.g i).n (R i) (N i) (Z i) (a i) (L i)
      (sub i) (ha i) (sm i) (left i) (hw i) (hh i) (low i) (hl i)
      (hs i) (hn i) (hr i)).val.output.data := by
  have ng : Size c G := bot.len.le fun i => (Canvas.length (low i).output).ge
  exact ⟨Has.opposing sc b t z bot sub ha sm left hw hh hl hs hn hr,
    (((sc.size hr).cat ng).cat (sc.size hn)).le fun _ => (Canvas.length _).le⟩

end

theorem Has.finish {half : ∀ i, Plan (A i) (gap (P i)/2) (S i).h}
    {whole : ∀ i, Plan (B i) (gap (P i)) (S i).h}
    (k : Scale c) (p : Has c P) (f : Has c F) (n : Has c N) (l : Has c L)
    (ha : Draw c fun i => (half i).output.data)
    (hb : Draw c fun i => (whole i).output.data)
    (v : ∀ i, Groups (P i) (S i) (T i) (F i) (R i) (d i) (A i) (B i) (N i))
    (j : ∀ i, Pivot (P i) (S i) (F i) (L i))
    (g : ∀ i, Room (P i) (N i) (F i) (L i))
    (hP : ∀ i, (P i).length ≤ (c.g i).n) (hN : ∀ i, (N i).length ≤ (c.g i).n)
    (few : ∀ i, Few (N i)) :
    Has c fun i => (Alg.finish (c.g i).m (c.g i).n (v i) (j i) (g i)
      (half i) (whole i) (hP i) (hN i) (few i)).val.output.data := by
  have m := k.size hP
  have z : Has c fun i => Z (F i) := c.H.sub f.w
  have hm (i : I) : Z (F i) < W-L i := sub_pos.mp (g i).pos
  have cap (i : I) : Universal.excess (P i) (Z (F i)) ≤ (W-L i-Z (F i))^2/2 := by
    linarith only [(g i).cap,sq_nonneg (span (P i) (N i) (Z (F i)))]
  let t (i : I) := Alg.turn (P i) (W-L i) (Z (F i)) (hm i) (cap i)
  have w := p.bisection m (c.W.sub l) z hm cap
  obtain ⟨nu,nv⟩ := m.parts fun i => (t i).perm
  let v' (i : I) := Alg.shorten (v i).toLong (j i) (t i).perm (t i).tall
  have b := p.shorten m w.snd l (fun i => (v i).toLong) j (fun i => (t i).perm) (fun i => (t i).tall)
  obtain ⟨nc,nr⟩ := nv.parts fun i => (v' i).perm
  have x := b.fst.width nc
  have y := b.snd.width nr
  have u := w.fst.width nu
  have q := Draw.assign (c.W.sub (p.width m)) (c.H.sub y) (z.sub x) ha.swap hb.swap
  have wall := w.fst.row nu
  have col := (b.fst.row nc).swap.above q.2 x
  have right := f.origin.swap.above col f.w
  simp only [Alg.finish,replace_eq,side_eq,above_eq,turned_eq,row_eq,swap_eq,origin_eq,alloc_high,mono_eq]
  refine Draw.has ((wall.side ?_ u).side right (c.W.sub l))
  apply Draw.opposing k
  · exact b.snd
  · exact n
  · exact z.add (((c.W.sub l).sub z).sub u)
  · simp only [alloc_low,mono_eq,swap_eq]
    exact q.1

end Universal.RAM
