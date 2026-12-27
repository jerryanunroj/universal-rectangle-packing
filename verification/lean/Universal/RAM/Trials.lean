import Universal.RAM.Join

/-! # Exact shelf trials -/

noncomputable section
namespace Universal.RAM
open Alg

def trialSweep (P l : Tiles) (B D u : ℝ) (p : Tile)
    (ord : Desc Tile.h (p :: l)) (sm : ∀ q ∈ l, q.w ≤ u) :=
  (sweep (Cursor.start P true D (by simp)) B u (unchanged p) (l.map unchanged)
    (by rw [pads_cons,pads_unchanged];exact ord) (by rwa [pads_unchanged])).result

section
variable {P T a l : Tiles} {S : Tile} {B D : ℝ} {M : Model} {n : ℕ}
    (i : Start P S T) (base : Base B D) (hp : width P ≤ B)
    (count : P.length ≤ n) (len : l.length ≤ n) (few : Few l)
    (g : Plan a (B-width P) S.h) (p : Tile)
    (ord : Desc Tile.h (p :: l)) (sm : ∀ q ∈ l, q.w ≤ S.h)
    (eq : bag (a ++ p :: l) = bag (S :: T))

theorem exact_eq :
    drawing (exactTest M i base hp count len few a g p ord sm eq).val =
      (picture (trialSweep P l B D S.h p ord sm)).map (together P B g.output.data) := by
  unfold exactTest
  dsimp only
  cases e : trialSweep P l B D S.h p ord sm with
  | no f =>
    unfold trialSweep at e
    erw [match_no e]
    rfl
  | yes z =>
    unfold trialSweep at e
    erw [match_yes e]
    let t := tierBands (z.data.map Place.y) P (fun q h => (i.row q h).2)
    let j := assembleAt t z g hp (Hgt.le.trans base.bounds.2.2.1) S.hn
      (i.uh.le.trans base.bounds.2.2.1) (fun _ h => List.mem_map_of_mem h)
    have hh : bag (P ++ a ++ raw (unchanged p :: l.map unchanged)) = bag (P ++ S :: T) := by
      rw [List.append_assoc,raw_cons,raw_unchanged]
      exact congrArg (bag P + ·) eq |> fun h => by simpa only [bag_append,unchanged] using h
    apply congrArg Option.some
    apply (base_eq base (j.congr hh)).trans
    exact congrArg (fun x => orient B (side x g.output.data (width P) ++ z.data))
      (tierBands_eq _ _ (fun q h => (i.row q h).2))

theorem single_fail (h : ℝ) (hh : S.h ≤ D-h) (hl : ∀ p ∈ l, p.h ≤ h)
    (e : bag (a ++ l) = bag (S :: T)) (fail : B-width l < block P (D-h)) :
    drawing (singleTest M i base hp count a l few g h hh hl e).val = none := by
  rw [singleTest,dite_eq_left fail]
  rfl

theorem single_pass (h : ℝ) (hh : S.h ≤ D-h) (hl : ∀ p ∈ l, p.h ≤ h)
    (e : bag (a ++ l) = bag (S :: T)) (pass : ¬B-width l < block P (D-h)) :
    drawing (singleTest M i base hp count a l few g h hh hl e).val =
      some (together P B g.output.data (positions (l.map unchanged) (block P (D-h)) (D-h))) := by
  rw [singleTest,dite_eq_right pass]
  dsimp only
  change some (Plan.base _ _).output.data = _
  rw [base_eq]
  apply congrArg Option.some
  apply congrArg (orient B)
  have start := line_data (l.map unchanged) (block P (D-h)) (D-h) h
    (by rw [pads_unchanged];exact hl)
  let z := (line (l.map unchanged) (block P (D-h)) (D-h) h
    (by rw [pads_unchanged];exact hl)).data
  let f := fun x : Plot => side (row (bands P (x.map Place.y)).data) g.output.data (width P) ++ x
  apply Eq.trans _ (congrArg f start)
  exact congrArg (fun x => side x g.output.data (width P) ++ z)
    (tierBands_eq (z.map Place.y) P (fun q h => (i.row q h).2))

end

variable {I A : Type} {c : Ctx I A} {P T l a : I → Tiles} {S p : I → Tile} {B D z : I → ℝ}
    {g : ∀ i, Plan (a i) (B i - Universal.width (P i)) (S i).h}

theorem Has.exactTest (scale : Scale c) (s : Has c P) (x : Has c B) (y : Has c D)
    (u : Has c S) (v : Has c p) (r : Has c l) (bot : Draw c fun i => (g i).output.data)
    (e : ∀ i, Start (P i) (S i) (T i)) (b : ∀ i, Base (B i) (D i))
    (hp : ∀ i, Universal.width (P i) ≤ B i) (hn : ∀ i, (P i).length ≤ (c.g i).n)
    (len : ∀ i, (l i).length ≤ (c.g i).n) (f : ∀ i, Few (l i))
    (o : ∀ i, Desc Tile.h (p i :: l i)) (sm : ∀ i, ∀ q ∈ l i, q.w ≤ (S i).h)
    (eq : ∀ i, bag (a i ++ p i :: l i) = bag (S i :: T i)) :
    Has c fun i => drawing (Alg.exactTest (c.g i).m (e i) (b i) (hp i) (hn i) (len i)
      (f i) (a i) (g i) (p i) (o i) (sm i) (eq i)).val := by
  have n := scale.size len
  have m := n.map (fun _ => Alg.unchanged)
  have test : Has c fun i => picture (trialSweep (P i) (l i) (B i) (D i) (S i).h (p i)
      (o i) (sm i)) := by
    refine s.sweep (scale.size hn) v.unchanged (r.pad n) m (c.flag true) x y u.h (by simp) ?_ ?_ ?_
    · intro i _;exact (List.length_map _).trans_le (f i)
  apply test.canvasCases ((m.cons (fun i => Alg.unchanged (p i))).map (fun _ => Item.p))
  · intro J j z hz d
    have k (i : J) : (z i).data.length ≤ limit+1 := by
      rw [(z i).length,raw_length,List.length_cons,List.length_map]
      exact Nat.succ_le_succ (f _)
    refine (Draw.assemble (s.pull j) ((scale.size hn).pull j) (x.pull j) (bot.pull j) d _ k).some.congr ?_
    intro i
    rw [exact_eq,hz]
    rfl
  · intro J j z hz
    apply (c.pull j).none.congr
    intro i
    rw [exact_eq,hz]
    rfl

theorem Has.singleTest (scale : Scale c) (s : Has c P) (x : Has c B) (y : Has c D)
    (r : Has c l) (t : Has c z) (bot : Draw c fun i => (g i).output.data)
    (e : ∀ i, Start (P i) (S i) (T i)) (b : ∀ i, Base (B i) (D i))
    (hp : ∀ i, Universal.width (P i) ≤ B i) (hn : ∀ i, (P i).length ≤ (c.g i).n)
    (f : ∀ i, Few (l i)) (hh : ∀ i, (S i).h ≤ D i-z i)
    (hl : ∀ i, ∀ p ∈ l i, p.h ≤ z i) (eq : ∀ i, bag (a i ++ l i) = bag (S i :: T i)) :
    Has c fun i => drawing (Alg.singleTest (c.g i).m (e i) (b i) (hp i) (hn i) (a i)
      (l i) (f i) (g i) (z i) (hh i) (hl i) (eq i)).val := by
  have n := scale.size hn
  have m : Size c l := (c.const limit).le f
  have w := s.block n (y.sub t)
  apply ((x.sub (r.width m)).lt w).byTest
  · intro J j h
    exact (c.pull j).none.congr fun i => (single_fail _ _ _ _ _ _ _ _ _ _ (h i)).symm
  · intro J j h
    have p := (r.pad m).draw (m.map _) w (y.sub t)
    have q := Draw.assemble s n x bot p limit (fun i => by
      rw [positions_len,List.length_map];exact f i)
    exact q.some.pull j |>.congr fun i => (single_pass _ _ _ _ _ _ _ _ _ _ (h i)).symm

end Universal.RAM
