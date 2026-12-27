import Universal.Groups

/-! # Identifying the first block

Filtering the first block of any failed trace by height recovers the
entire upper stack, with multiplicities. The block includes the next
leader, and excludes the original leader. -/

noncomputable section
namespace Universal
variable {P T R A B N Q : Tiles} {S F : Tile} {d : ℝ}

def inStack (P : Tiles) (t : Tile) : Bool := decide (gap P < t.h)

theorem Groups.trace (i : Groups P S T F R d A B N)
    (perm : Q.Perm R) (crash : Crash P W S.h (Z F) F.h (flat Q)) :
    ∃ a n r, flat Q = a ++ n :: r ∧ block P (Z F) + F.h + width a ≤ W ∧
      W < block P (Z F) + F.h + width a + n.w ∧
      Crash P W S.h (Z F-n.h) n.w r ∧
      (∀ p ∈ r, p.h ≤ gap P) ∧
      ((a ++ [n]).filter (inStack P)).Perm (flat N) := by
  have sm (U : Tiles) (h : Small (gap P) S.h U) : (flat U).filter (inStack P) = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun t ht hit => not_lt.mpr (h _ (mem_flat.mp ht)).2.2 (of_decide_eq_true hit)
  have lg : (flat N).filter (inStack P) = flat N :=
    List.filter_eq_self.mpr fun t ht => decide_eq_true (i.large _ (mem_flat.mp ht))
  have pick : ((flat Q).filter (inStack P)).Perm (flat N) := by
    have z : (flat Q).Perm (flat (A ++ B ++ N)) := (perm.trans i.parts.symm).map Tile.turn
    have h := z.filter (inStack P)
    rwa [flat_append,flat_append,List.filter_append,List.filter_append,
      sm _ i.smallA,sm _ i.smallB,lg,List.nil_append,List.nil_append] at h
  have cap := i.charge_le (a := []) ((perm.cons F).trans i.perm)
  rw [area_nil] at cap
  have c : slack P W S.h (Z F) (flat Q) ≤ eta P S F W H := by
    linarith only [cap,excess_nn P (Z F)]
  have sides : ∀ p ∈ flat Q, p.h ≤ p.w :=
    fun p h => (i.rem p.turn (perm.mem_iff.mp (mem_flat.mp h))).1
  generalize e : flat Q = l at crash sides c pick
  cases crash with
  | stop bad => rcases bad with h|h <;> linarith only [h,i.uh,i.leader_room]
  | @step _ _ a n r _ room force tall short small next =>
    have hr := first_block i.gp (by linarith only [i.cap,sq_pos_of_pos i.gp])
      i.block_cost i.uh i.wu' force tall short small
      (fun p hp => sides p (List.mem_append_right _ (.tail _ hp))) next c i.hpos.le
    have none : r.filter (inStack P) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp hit => not_lt.mpr (hr p hp) (of_decide_eq_true hit)
    refine ⟨a,n,r,rfl,room,force,next,hr,?_⟩
    rwa [← List.singleton_append (x := n),← List.append_assoc,List.filter_append,
      none,List.append_nil] at pick

end Universal
