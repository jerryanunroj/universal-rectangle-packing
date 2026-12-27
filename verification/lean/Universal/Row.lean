import Universal.Layout

/-! # Profiles of a standing row -/

noncomputable section
namespace Universal

/-- The occupied width strictly above the indicated height. -/
def block (l : Tiles) (z : ℝ) : ℝ := mass (fun p => if z < p.h then p.w else 0) l
def excess (l : Tiles) (z : ℝ) : ℝ := mass (fun p => p.w * max (p.h - z) 0) l
def over (l : Tiles) (z : ℝ) : ℝ := mass (fun p => if z < p.w then p.h else 0) l

variable {p : Tile} {l k : Tiles} {u v w b d x y z : ℝ}

@[simp] theorem block_nil : block [] z = 0 := rfl
@[simp] theorem block_cons : block (p :: l) z = (if z < p.h then p.w else 0) + block l z :=
  mass_cons
@[simp] theorem block_append : block (l ++ k) z = block l z + block k z := mass_append
theorem block_perm (h : l.Perm k) (z : ℝ) : block l z = block k z := mass_perm h
theorem block_nn (l : Tiles) (z : ℝ) : 0 ≤ block l z :=
  mass_nonneg fun p _ => by split; exacts [p.wn, le_rfl]
theorem block_le (l : Tiles) (z : ℝ) : block l z ≤ width l :=
  mass_mono fun p _ => by split; exacts [le_rfl, p.wn]
theorem block_ge (hp : p ∈ l) (hz : z < p.h) : p.w ≤ block l z := by
  have hh := le_mass (f := fun q => if z < q.h then q.w else 0) hp
    (fun q _ => by split; exacts [q.wn,le_rfl])
  simpa only [block, ite_eq_left hz] using hh
theorem block_full (h : ∀ p ∈ l, z < p.h) : block l z = width l :=
  mass_congr fun p hp => ite_eq_left (h p hp)
theorem block_zero (h : ∀ p ∈ l, p.h ≤ z) : block l z = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.forall_mem_cons] at h
    rw [block_cons, ite_eq_right (not_lt.mpr h.1), ih h.2, zero_add]
theorem block_anti (l : Tiles) (h : x ≤ y) : block l y ≤ block l x := by
  apply mass_mono
  intro p _
  by_cases hh : y < p.h
  · rw [ite_eq_left hh, ite_eq_left (h.trans_lt hh)]
  · rw [ite_eq_right hh]
    split; exacts [p.wn, le_rfl]

@[simp] theorem over_nil : over [] z = 0 := rfl
@[simp] theorem over_cons : over (p :: l) z = (if z < p.w then p.h else 0) + over l z :=
  mass_cons
@[simp] theorem over_append : over (l ++ k) z = over l z + over k z := mass_append
@[simp] theorem block_flat : block (flat l) z = over l z := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]; rfl
@[simp] theorem over_flat : over (flat l) z = block l z := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]; rfl
theorem over_nn (l : Tiles) (z : ℝ) : 0 ≤ over l z := block_flat ▸ block_nn (flat l) z
theorem over_perm (h : l.Perm k) (z : ℝ) : over l z = over k z := mass_perm h
theorem over_ge (hp : p ∈ l) (hz : z < p.w) : p.h ≤ over l z := by
  rw [← block_flat]
  exact block_ge (p := p.turn) (mem_flat.mpr hp) hz
theorem over_zero (h : ∀ p ∈ l, p.w ≤ z) : over l z = 0 := by
  rw [← block_flat]
  exact block_zero fun p hp => h _ (mem_flat.mp hp)

@[simp] theorem excess_nil : excess [] z = 0 := rfl
@[simp] theorem excess_cons : excess (p :: l) z = p.w * max (p.h - z) 0 + excess l z :=
  mass_cons
@[simp] theorem excess_append : excess (l ++ k) z = excess l z + excess k z := mass_append
theorem excess_perm (h : l.Perm k) (z : ℝ) : excess l z = excess k z := mass_perm h
theorem excess_nn (l : Tiles) (z : ℝ) : 0 ≤ excess l z :=
  mass_nonneg fun p _ => mul_nonneg p.wn (le_max_right _ _)
theorem excess_zero (h : ∀ p ∈ l, p.h ≤ z) : excess l z = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.forall_mem_cons] at h
    simp [ih h.2, max_eq_right (sub_nonpos.mpr h.1)]

theorem area_eq (h : ∀ p ∈ l, z ≤ p.h) : area l = width l * z + excess l z := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.forall_mem_cons] at h
    rw [area_cons, ih h.2, width_cons, excess_cons, max_eq_left (sub_nonneg.mpr h.1)]
    unfold Tile.area
    ring

theorem block_slice (l : Tiles) (h : x ≤ y) :
    block l y * (y - x) + excess l y ≤ excess l x := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [block_cons, excess_cons, excess_cons]
    by_cases hy : y < p.h
    · rw [ite_eq_left hy, max_eq_left (sub_nonneg.mpr hy.le),
        max_eq_left (sub_nonneg.mpr (h.trans hy.le))]
      linarith only [ih]
    · rw [ite_eq_right hy, max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))]
      linarith only [ih, mul_nonneg p.wn (le_max_right (p.h - x) (0:ℝ))]

theorem block_area (l : Tiles) (h : x ≤ y) : block l y * (y - x) ≤ excess l x :=
  le_trans (le_add_of_nonneg_right (excess_nn l y)) (block_slice l h)

theorem excess_anti (l : Tiles) (h : x ≤ y) : excess l y ≤ excess l x :=
  le_trans (le_add_of_nonneg_left (mul_nonneg (block_nn l y) (sub_nonneg.mpr h)))
    (block_slice l h)

theorem cut_height (l : Tiles) (z : ℝ) :
    ∃ a b : Tiles, (a ++ b).Perm l ∧ (∀ p ∈ a, z < p.h) ∧ (∀ p ∈ b, p.h ≤ z) ∧
      width a = block l z ∧ excess a z = excess l z := by
  obtain ⟨a,b,h,h₁,h₂⟩ := split (fun p => z < p.h) l
  have hn : ∀ p ∈ b, p.h ≤ z := fun p hp => le_of_not_gt (h₂ p hp)
  refine ⟨a,b,h,h₁,hn,?_,?_⟩
  · rw [← block_perm h z, block_append, block_full h₁, block_zero hn, add_zero]
  · rw [← excess_perm h z, excess_append, excess_zero hn, add_zero]

/-- Exact horizontal reach of the relevant prefix at every height. -/
def Row (l : Tiles) (z : Place) : Prop :=
  0 ≤ z.x ∧ z.y = 0 ∧ z.x + z.w ≤ width l ∧
  z.toTile ∈ l ∧ ∀ t, t < z.h → z.x + z.w ≤ block l t

theorem row_sorted (h : Desc Tile.h l) : Pack l (Row l) := by
  induction l with
  | nil => exact .nil
  | cons p l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    have a : Pack [p] (fun z => z = (⟨p,0,0⟩ : Place)) :=
      Pack.one ⟨p,0,0⟩ rfl
    have b : Pack l (fun z => p.w ≤ z.x ∧ Row (p :: l) z) := by
      apply (ih h₂).move p.w 0
      rintro z ⟨hx,hy,hw,hz,ht⟩
      simp only [Place.move, Row, width_cons, block_cons]
      refine ⟨by linarith, by linarith [p.wn], by linarith, by linarith, .tail _ hz, ?_⟩
      intro t ht'
      rw [ite_eq_left (ht'.trans_le (h₁ z.toTile hz))]
      linarith only [ht t ht']
    apply a.join b
    · rintro i j rfl hj
      exact .inl (by simpa only [zero_add] using hj.1)
    · rintro i rfl
      simp only [Row, width_cons, block_cons, zero_add]
      exact ⟨le_rfl,trivial,le_add_of_nonneg_right (width_nn l),by simp,fun t ht => by
        rw [ite_eq_left ht]; exact le_add_of_nonneg_right (block_nn l t)⟩
    · exact fun _ hj => hj.2

theorem row (l : Tiles) : Pack l (Row l) := by
  obtain ⟨a,ha,h⟩ := sorted Tile.h l
  apply (row_sorted h).perm ha |>.mono
  rintro z ⟨hx,hy,hw,hz,ht⟩
  rw [width_perm ha] at hw
  exact ⟨hx,hy,hw,ha.mem_iff.mp hz,fun t ht' => by rw [← block_perm ha]; exact ht t ht'⟩

/-- Available region above both the floor and the standing row. -/
def Free (l : Tiles) (b d u : ℝ) (z : Place) : Prop :=
  block l z.y ≤ z.x ∧ u ≤ z.y ∧ z.x + z.w ≤ b ∧ z.y + z.h ≤ d

theorem Free.bound {z : Place} (h : Free l b d u z) (hu : 0 ≤ u) : Box 0 0 b d z :=
  ⟨(block_nn _ _).trans h.1,hu.trans h.2.1,by simpa only [zero_add] using h.2.2.1,
   by simpa only [zero_add] using h.2.2.2⟩

theorem assemble {r : Tiles} (hp : width l ≤ b) (hd : ∀ p ∈ l, p.h ≤ d)
    (hu : 0 ≤ u) (hud : u ≤ d) (hg : Fits k (b - width l) u)
    (ht : Pack r (Free l b d u)) : Fits (l ++ k ++ r) b d := by
  have joined := (row l).union (hg.atPos (width l) 0) (fun _ _ i j => .inl (i.2.2.1.trans j.1))
  apply joined.join ht
  · intro i j hi hj
    rcases hi with hi | hi
    · by_cases h : j.y < i.h
      · exact .inl ((hi.2.2.2.2 _ h).trans hj.1)
      · exact .inr (.inr (.inl (by linarith only [hi.2.1,h])))
    · exact .inr (.inr (.inl (by linarith only [hi.2.2.2,hj.2.1])))
  · intro i hi
    rcases hi with hi|hi
    · exact ⟨hi.1,hi.2.1.ge,by linarith only [hi.2.2.1,hp],
        by linarith only [hi.2.1,hd i.toTile hi.2.2.2.1]⟩
    · exact ⟨(width_nn _).trans hi.1,hi.2.1,by linarith only [hi.2.2.1],
        by linarith only [hi.2.2.2,hud]⟩
  · exact fun _ hz => hz.bound hu

end Universal
