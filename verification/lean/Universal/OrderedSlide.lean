import Universal.Slide

/-! # Sliding in the specified order

Both lists here have their actual horizontal side first. In the main
proof P denotes the original upright row, so its lower stack is flat P.
The marks for B and N are therefore written as marks (flat B) N Z.
Taking a sublist of B keeps occurrences and their relative order. -/

noncomputable section
namespace Universal

def stackFrom (y : ℝ) : Tiles → List Place
  | [] => []
  | p :: l => ⟨p,0,y⟩ :: stackFrom (y+p.h) l

variable {B N R : Tiles} {Z a x y : ℝ} {i : Place}

@[simp] theorem stacked_tiles (l : Tiles) (y : ℝ) :
    (stackFrom y l).map Place.toTile = l := by
  induction l generalizing y with
  | nil => rfl
  | cons p l ih => simp [stackFrom,ih]

theorem stacked_mem (hi : i ∈ stackFrom y R) : i.toTile ∈ R := by
  rw [← stacked_tiles R y]
  exact List.mem_map.mpr ⟨i,hi,rfl⟩

theorem stacked_bounds (hi : i ∈ stackFrom y R) :
    i.x = 0 ∧ y ≤ i.y ∧ i.y+i.h ≤ y + height R := by
  induction R generalizing y with
  | nil => simp [stackFrom] at hi
  | cons p l ih =>
    rw [stackFrom] at hi
    rw [height_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨rfl,le_rfl,by simpa only [add_assoc] using
        (le_add_of_nonneg_right (height_nn l) : y+p.h ≤ y+p.h+height l)⟩
    obtain ⟨a,b,c⟩ := ih hi
    exact ⟨a,by linarith only [p.hn,b],by linarith only [c]⟩

theorem stacked_order (R : Tiles) (y : ℝ) :
    (stackFrom y R).Pairwise fun i j => i.y+i.h ≤ j.y := by
  induction R generalizing y with
  | nil => exact .nil
  | cons p l ih => exact .cons (fun j h => (stacked_bounds h).2.1) (ih _)

theorem stacked_top (ord : Desc Tile.w R) (hi : i ∈ stackFrom y R) (hx : x < i.w) :
    i.y+i.h ≤ y + over R x := by
  induction R generalizing y with
  | nil => simp [stackFrom] at hi
  | cons p l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    rw [stackFrom] at hi
    rw [over_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · change x < p.w at hx
      rw [ite_eq_left hx]
      exact add_le_add_right (le_add_of_nonneg_right (over_nn l x)) _
    rw [ite_eq_left (hx.trans_le (head _ (stacked_mem hi)))]
    linarith only [ih tail hi]

theorem over_sublist (sub : R.Sublist B) (x : ℝ) : over R x ≤ over B x := by
  unfold over mass
  apply (sub.map _).sum_le_sum
  intro a h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  split; exacts [p.hn,le_rfl]

def opposed (R N : Tiles) (D : ℝ) :=
  stackFrom 0 R ++ (stackFrom 0 N).map (fun z => z.reflect D H)

/-- The two specified stacks have the input labels and dimensions
in the same order, are pairwise separated and are contained in the
wider column. The original lower and upper stacks may both be too tall. -/
theorem slide_ordered (bo : Desc Tile.w B) (no : Desc Tile.w N)
    (sub : R.Sublist B) (small : ∀ p ∈ N, span (flat B) N Z < p.w ∧ p.w ≤ Z)
    (ha : span (flat B) N Z < a) (hw : ∀ p ∈ R, p.w ≤ Z+a) (hh : height R ≤ H) :
    let v := opposed R N (Z+a)
    v.map Place.toTile = R ++ N ∧ v.Pairwise Apart ∧ ∀ z ∈ v, Box 0 0 (Z+a) H z := by
  have ro : Desc Tile.w R := List.Pairwise.sublist sub bo
  have roof (p : Place) (hp : p ∈ stackFrom 0 N) :
      Box 0 0 (Z+a) H (p.reflect (Z+a) H) ∧
      over R (Z+a-p.x-p.w) ≤ H-p.y-p.h := by
    obtain ⟨pw,pu⟩ := small _ (stacked_mem hp)
    obtain ⟨y,_,hy,hp',g⟩ := clear_line ha (stacked_mem hp) pw pu
    rw [block_flat] at g
    have h := stacked_top no hp hp'
    obtain ⟨hx,hl,_⟩ := stacked_bounds hp
    have less := block_anti (flat B) (show Z-y ≤ Z+a-p.x-p.w by linarith only [hx,hy])
    rw [block_flat,block_flat] at less
    have h₁ := (over_sublist sub _).trans less
    have hn := over_nn R (Z+a-p.x-p.w)
    have a₀ := (span_nn _ _ _).trans ha.le
    simp only [Box,Place.reflect]
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> linarith only [g,h,hx,hl,h₁,hn,a₀,pu]
  simp only [opposed,List.map_append,stacked_tiles,List.map_map,List.pairwise_append,
    List.pairwise_map,List.forall_mem_append,List.forall_mem_map]
  refine ⟨congrArg (R ++ ·) (stacked_tiles N 0),⟨?_,?_,?_⟩,?_,fun p hp => (roof p hp).1⟩
  · exact (stacked_order R 0).imp fun h => .inr (.inr (.inl h))
  · apply (stacked_order N 0).imp
    intro p q h
    exact .inr (.inr (.inr (by simp only [Place.reflect]; linarith only [h])))
  · intro i hi p hp
    rcases le_or_gt (i.x+i.w) (p.reflect (Z+a) H).x with h|h
    · exact .inl h
    right; right; left
    rw [(stacked_bounds hi).1,zero_add] at h
    have top := stacked_top ro hi h
    rw [zero_add] at top
    exact top.trans (roof p hp).2
  · intro i hi
    obtain ⟨hx,hl,ht⟩ := stacked_bounds hi
    exact ⟨hx.ge,hl,by rw [hx];exact add_le_add_right (hw _ (stacked_mem hi)) _,
      ht.trans (add_le_add_right hh _)⟩

end Universal
