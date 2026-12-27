import Universal.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Indexed families

The input sides may be given in either order. Each occurrence receives
its own lower left corner and independently oriented dimensions. -/

noncomputable section
namespace Universal

universe v
variable {ι : Type v}

structure Admissible (w h : ι → ℝ) : Prop where
  sides : ∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1
  total : ∃ s : ℝ, s ≤ 1 ∧ HasSum (fun i => w i * h i) s

/-- The first pair gives the lower left corner and the second the
oriented width and height. -/
abbrev Coord := (ℝ × ℝ) × (ℝ × ℝ)

def Inside (D d : ℝ) (z : Coord) : Prop :=
  0 ≤ z.1.1 ∧ 0 ≤ z.1.2 ∧ z.1.1 + z.2.1 ≤ D ∧ z.1.2 + z.2.2 ≤ d

def Oriented (w h : ℝ) (z : Coord) : Prop := z.2 = (w,h) ∨ z.2 = (h,w)

def Separate (z q : Coord) : Prop :=
  z.1.1 + z.2.1 ≤ q.1.1 ∨ q.1.1 + q.2.1 ≤ z.1.1 ∨
  z.1.2 + z.2.2 ≤ q.1.2 ∨ q.1.2 + q.2.2 ≤ z.1.2

def Orthogonal (D d : ℝ) (w h : ι → ℝ) : Prop :=
  ∃ z : ι → Coord, (∀ i, Oriented (w i) (h i) (z i) ∧ Inside D d (z i)) ∧
    ∀ i j, i ≠ j → Separate (z i) (z j)

def Place.coord (z : Place) : Coord := ((z.x,z.y),(z.w,z.h))

variable {w h : ι → ℝ} {D d : ℝ}

/-- The finite area bound follows from convergence of the nonnegative series. -/
theorem Admissible.sum_le (a : Admissible w h) (s : Finset ι) :
    ∑ i ∈ s, w i*h i ≤ 1 := by
  obtain ⟨r,hr,hs⟩ := a.total
  have t := hs.summable.sum_le_tsum s
    (fun i _ => (mul_pos (a.sides i).1 (a.sides i).2.2.1).le)
  rw [hs.tsum_eq] at t
  exact t.trans hr

def piece (a : Admissible w h) (i : ι) : Tile :=
  ⟨min (w i) (h i), max (w i) (h i),
    lt_min (a.sides i).1 (a.sides i).2.2.1,(a.sides i).1.trans_le (le_max_left _ _),0⟩

theorem piece_valid (a : Admissible w h) (i : ι) : (piece a i).valid :=
  ⟨min_le_max,max_le (a.sides i).2.1 (a.sides i).2.2.2⟩

theorem piece_area (a : Admissible w h) (i : ι) :
    (piece a i).area = w i * h i := by
  unfold Tile.area piece
  rcases le_total (w i) (h i) with ht|ht
  · simp [min_eq_left ht,max_eq_right ht]
  · simp [min_eq_right ht,max_eq_left ht,mul_comm]

theorem piece_orientation (a : Admissible w h) (i : ι) (p : Place)
    (eq : p.toTile.shape = (piece a i).shape) : Oriented (w i) (h i) p.coord := by
  have v := (piece_valid a i).1
  rw [Tile.shape,Tile.shape,min_eq_left v,max_eq_right v] at eq
  have eq := congrArg Prod.fst eq
  change (min p.w p.h,max p.w p.h) = (min (w i) (h i),max (w i) (h i)) at eq
  unfold Oriented Place.coord
  grind

theorem pieces_area (a : Admissible w h) (s : Finset ι) :
    area (s.toList.map (piece a)) = ∑ i ∈ s, w i * h i := by
  classical
  unfold area mass
  simp only [List.map_map, Function.comp_def,piece_area,← List.sum_toFinset _ s.nodup_toList,
    Finset.toList_toFinset]

/-- Match one occurrence, remove it, and continue. The induction
does not require the shapes to be distinct. -/
theorem label (f : ι → Tile) (l : List ι) (v : List Place)
    (hn : l.Nodup) (apart : v.Pairwise Apart)
    (matchShapes : bag (v.map Place.toTile) = bag (l.map f)) :
    ∃ z : ι → Place, (∀ i ∈ l, z i ∈ v ∧ (z i).toTile.shape = (f i).shape) ∧
      ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Apart (z i) (z j) := by
  classical
  induction l generalizing v with
  | nil =>
    exact ⟨fun _ => ⟨⟨1,1,one_pos,one_pos,0⟩,0,0⟩,by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have hmem : (f i).shape ∈ (v.map Place.toTile).map Tile.shape :=
      (Multiset.coe_eq_coe.mp matchShapes).mem_iff.mpr (by simp)
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hmem
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    obtain ⟨u,r,rfl⟩ := List.mem_iff_append.mp ht
    have pm : (u ++ t :: r).Perm (t :: (u ++ r)) := List.perm_middle
    have step := pm.pairwise apart (fun h => h.symm)
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp step
    rw [bag_perm (pm.map _),List.map_cons,List.map_cons,bag_cons,bag_cons,he] at matchShapes
    obtain ⟨z,hz,hpair⟩ := ih (u ++ r) hn rest (add_left_cancel matchShapes)
    let y (j : ι) := if j = i then t else z j
    have first : y i = t := by simp [y]
    have tail (j : ι) (hj : j ∈ l) : y j = z j :=
      by have h : j ≠ i := fun h => hi (h ▸ hj)
         simp [y,h]
    refine ⟨y,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · rw [first]; exact ⟨by simp,he⟩
      rw [tail _ hj]
      exact ⟨pm.mem_iff.mpr (.tail _ (hz _ hj).1),(hz _ hj).2⟩
    · intro j hj k hk h
      rcases List.mem_cons.mp hj with ji|mj <;> rcases List.mem_cons.mp hk with ki|mk
      · exact (h (ji.trans ki.symm)).elim
      · rw [ji,first,tail _ mk]; exact head _ (hz _ mk).1
      · rw [ki,first,tail _ mj]; exact (head _ (hz _ mj).1).symm
      · rw [tail _ mj,tail _ mk]; exact hpair _ mj _ mk h

theorem finite_coords (a : Admissible w h) (s : Finset ι) :
    ∃ z : ι → Coord, (∀ i ∈ s, Oriented (w i) (h i) (z i) ∧ Inside W H (z i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Separate (z i) (z j) := by
  have hv : ∀ p ∈ s.toList.map (piece a), p.valid := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact piece_valid a i
  obtain ⟨v,hv',hp,hb⟩ := finite_packing _ hv ((pieces_area a s).trans_le (a.sum_le s))
  obtain ⟨z,inside,sep⟩ := label (piece a) _ _ s.nodup_toList hp hv'
  refine ⟨fun i => (z i).coord,?_,?_⟩
  · intro i hi
    obtain ⟨hm,he⟩ := inside i (Finset.mem_toList.mpr hi)
    exact ⟨piece_orientation a i (z i) he,by
      simpa only [Inside,Place.coord,Box,zero_add] using hb _ hm⟩
  · exact fun i hi j hj => sep i (Finset.mem_toList.mpr hi) j (Finset.mem_toList.mpr hj)

end Universal
