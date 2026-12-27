import Universal.RAM.Alone

/-! # The layouts along the edge of the short-base box -/

noncomputable section
namespace Universal.RAM
open Alg

section
variable {P A N : Tiles} {S : Tile}

theorem edge_eq (i : Short P S A N) (gap : Plan A (q P) S.h)
    (hn : N ≠ []) (ht : Plan N (W-1) (H-S.w)) :
    (edgePlan i gap hn ht).output.data =
      (invert (rotate (row (bands P [W-S.h]).data)) H ++ rotate gap.output.data) ++
      (shift (rotate [Place.mk S 0 0]) (W-S.h) 0 ++ shift ht.output.data 1 S.w) := by
  let t := tierBands [W-S.h] P (fun p h => (i.row p h).2)
  change (t.data.map (fun z => z.swap.invert H) ++ rotate gap.output.data) ++
    (shift (rotate [Place.mk S 0 0]) (W-S.h) 0 ++ shift ht.output.data 1 S.w) = _
  have d : t.data = row (bands P [W-S.h]).data :=
    tierBands_eq _ _ (fun p h => (i.row p h).2)
  rw [← d]
  simp only [rotate,invert,List.map_map,Function.comp_def]
end

variable {I X : Type} {c : Ctx I X} {P A N : I → Tiles} {S t k : I → Tile}
  {gap : ∀ i, Plan (A i) (Universal.q (P i)) (S i).h}

theorem Has.edge {ht : ∀ i, Plan (N i) (W-1) (H-(S i).w)}
    (p : Has c P) (n : Size c P) (s : Has c S)
    (a : Draw c fun i => (gap i).output.data) (b : Draw c fun i => (ht i).output.data)
    (v : ∀ i, Short (P i) (S i) (A i) (N i)) (hn : ∀ i, N i ≠ []) :
    Has c fun i => (edgePlan (v i) (gap i) (hn i) (ht i)).output.data := by
  have z := c.W.sub s.h
  have r := (p.bands n z.single 1 (fun _ => le_rfl)).row (n.bands _)
  have left := (r.swap.invert c.H).cat a.swap
  have right := (s.origin.swap.move z c.zero).cat (b.move c.one s.w)
  exact (left.cat right).has.congr fun i => (edge_eq _ _ _ _).symm

theorem Has.onePiece (sc : Scale c) (p : Has c P) (s : Has c S) (x : Has c t)
    (a : Draw c fun i => (gap i).output.data)
    (v : ∀ i, Tests (P i) (S i) (A i) (t i) []) (len : ∀ i, (P i).length ≤ (c.g i).n) :
    Has c fun i => (Alg.one (c.g i).m (c.g i).n (v i) (gap i) (len i)).val.output.data := by
  simp only [Alg.one]
  apply fork (fun _ => showJob) (x.w.le (c.W.sub c.one))
  · intro J j h
    simp only [showJob]
    refine Has.edge (p.pull j) ((sc.size len).pull j) (s.pull j) (a.pull j) ?_ ?_ ?_
    exact x.origin.pull j
  · intro J j h
    simp only [showJob]
    apply dispatchNo (fun _ => display) (fun _ => display)
    · refine Has.singleTest (sc.pull j) (p.pull j) (c.W.pull j) (c.H.pull j)
        ((s.cons x.single).pull j) (s.h.pull j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      exact a.pull j
    · intro K r z e b
      exact b

theorem Has.twoPiece (sc : Scale c) (p : Has c P) (s : Has c S) (x : Has c t) (y : Has c k)
    (a : Draw c fun i => (gap i).output.data)
    (v : ∀ i, Tests (P i) (S i) (A i) (t i) [k i]) (len : ∀ i, (P i).length ≤ (c.g i).n) :
    Has c fun i => (Alg.two (c.g i).m (c.g i).n (v i) (gap i) (len i)).val.output.data := by
  have m := s.h.add (((c.W.sub (c.two.mul s.h)).sub x.w).max c.zero)
  have b := c.W.sub (s.w.max (x.w.add y.w))
  have n := sc.size len
  have u := p.partition n b m
  obtain ⟨nf,nr⟩ := n.partition (fun i => W-Max.max (S i).w ((t i).w+(k i).w))
    (fun i => (S i).h+depth (S i).h (t i).w)
  have mid := (u.snd.row nr).swap.above a.swap (u.snd.width nr)
  have left := (u.fst.row nf).side mid (u.fst.width nf)
  have right := s.origin.above ((x.cons y.single).row ((c.one_size _).cons _)) s.h
  simp only [Alg.two,replace_eq,side_eq,above_eq,turned_eq,mono_eq,row_eq,swap_eq,origin_eq,
    turn_a,turn_b]
  exact (left.side right b).has

end Universal.RAM
