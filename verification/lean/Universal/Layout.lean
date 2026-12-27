import Universal.Pieces

/-! # Orthogonal placements and cutting a box

The list of placements carries an occurrence of each input rectangle.
All constructions produce coordinates, allowing shared edges. Regions are
predicates on placements. This lets a staircase be one of the regions. -/

noncomputable section
namespace Universal

structure Place extends Tile where
  x : ℝ
  y : ℝ

def Apart (a b : Place) : Prop :=
  a.x + a.w ≤ b.x ∨ b.x + b.w ≤ a.x ∨ a.y + a.h ≤ b.y ∨ b.y + b.h ≤ a.y

theorem Apart.symm {a b : Place} (h : Apart a b) : Apart b a := by
  unfold Apart at *
  tauto

abbrev Zone := Place → Prop

def Box (x y w h : ℝ) (p : Place) : Prop :=
  x ≤ p.x ∧ y ≤ p.y ∧ p.x + p.w ≤ x + w ∧ p.y + p.h ≤ y + h

def Pack (l : Tiles) (R : Zone) : Prop :=
  ∃ v : List Place, bag (v.map Place.toTile) = bag l ∧ v.Pairwise Apart ∧ ∀ a ∈ v, R a

def Fits (l : Tiles) (w h : ℝ) := Pack l (Box 0 0 w h)

variable {l k : Tiles} {p : Tile} {R S T : Zone} {x y w h u v : ℝ}

theorem Pack.nil : Pack [] R :=
  ⟨[], rfl, .nil, by simp⟩

theorem Pack.one (a : Place) (ha : R a) : Pack [a.toTile] R :=
  ⟨[a], rfl, by simp, by simpa⟩

theorem Pack.congr (a : Pack l R) (eq : bag l = bag k) : Pack k R := by
  obtain ⟨b,hb,hh,h⟩ := a
  exact ⟨b,hb.trans eq,hh,h⟩

theorem Pack.perm (a : Pack l R) (eq : l.Perm k) : Pack k R := a.congr (bag_perm eq)

theorem Pack.mono (a : Pack l R) (ht : ∀ z, R z → T z) : Pack l T := by
  obtain ⟨b,hb,hh,h⟩ := a
  exact ⟨b,hb,hh,fun z hz => ht z (h z hz)⟩

theorem Pack.join (a : Pack l R) (b : Pack k S)
    (sep : ∀ i j, R i → S j → Apart i j)
    (left : ∀ i, R i → T i) (right : ∀ j, S j → T j) : Pack (l ++ k) T := by
  obtain ⟨la,ha,pa,ra⟩ := a
  obtain ⟨lb,hb,pb,rb⟩ := b
  refine ⟨la ++ lb, by rw [List.map_append, bag_append, ha, hb, bag_append],
    List.pairwise_append.mpr ⟨pa,pb,fun i hi j hj => sep i j (ra i hi) (rb j hj)⟩, ?_⟩
  intro z hz
  rcases List.mem_append.mp hz with h'|h'
  · exact left z (ra z h')
  · exact right z (rb z h')

theorem Pack.union (a : Pack l R) (b : Pack k S)
    (sep : ∀ i j, R i → S j → Apart i j) : Pack (l ++ k) (fun i => R i ∨ S i) :=
  a.join b sep (fun _ => Or.inl) (fun _ => Or.inr)

theorem Pack.push (a : Pack l R) (f : Place → Place)
    (same : ∀ z, (f z).toTile.shape = z.toTile.shape)
    (sep : ∀ i j, Apart i j → Apart (f i) (f j))
    (sub : ∀ z, R z → T (f z)) : Pack l T := by
  obtain ⟨b,hb,hh,hb'⟩ := a
  refine ⟨b.map f, ?_, List.pairwise_map.mpr (hh.imp (sep _ _)), ?_⟩
  · rw [← hb]
    simp only [bag, List.map_map, Function.comp_def, same]
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact sub _ (hb' _ hp)

def Place.move (z : Place) (x y : ℝ) : Place := ⟨z.toTile,z.x+x,z.y+y⟩
def Place.swap (z : Place) : Place := ⟨z.toTile.turn,z.y,z.x⟩
def Place.reflect (z : Place) (w h : ℝ) : Place := ⟨z.toTile,w-z.x-z.w,h-z.y-z.h⟩
def Place.invert (z : Place) (h : ℝ) : Place := ⟨z.toTile,z.x,h-z.y-z.h⟩

theorem Pack.move (a : Pack l R) (x y : ℝ)
    (sub : ∀ z, R z → T (z.move x y)) : Pack l T := by
  apply a.push (fun z => z.move x y) (fun _ => rfl) _ sub
  intro i j hij
  simp only [Apart, Place.move] at *
  rcases hij with h|h|h|h
  · exact .inl (by linarith only [h])
  · exact .inr (.inl (by linarith only [h]))
  · exact .inr (.inr (.inl (by linarith only [h])))
  · exact .inr (.inr (.inr (by linarith only [h])))

theorem Pack.swap (a : Pack l R)
    (sub : ∀ z, R z → T z.swap) : Pack l T := by
  apply a.push Place.swap (fun z => z.toTile.turn_shape) _ sub
  intro i j hij
  simp only [Apart, Place.swap, Tile.turn_h, Tile.turn_w] at *
  tauto

theorem Pack.reflect (a : Pack l R) (w h : ℝ)
    (sub : ∀ z, R z → T (z.reflect w h)) : Pack l T := by
  apply a.push (fun z => z.reflect w h) (fun _ => rfl) _ sub
  intro i j hij
  simp only [Apart, Place.reflect] at *
  rcases hij with h|h|h|h
  · exact .inr (.inl (by linarith only [h]))
  · exact .inl (by linarith only [h])
  · exact .inr (.inr (.inr (by linarith only [h])))
  · exact .inr (.inr (.inl (by linarith only [h])))

theorem Pack.invert (a : Pack l R) (h : ℝ)
    (sub : ∀ z, R z → T (z.invert h)) : Pack l T := by
  apply a.push (fun z => z.invert h) (fun _ => rfl) _ sub
  intro i j hij
  simp only [Apart, Place.invert] at *
  rcases hij with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (by linarith only [h])))
  · exact .inr (.inr (.inl (by linarith only [h])))

theorem Fits.nil : Fits [] w h := Pack.nil

theorem Fits.congr (a : Fits l w h) (eq : bag l = bag k) : Fits k w h :=
  Pack.congr a eq
theorem Fits.perm (a : Fits l w h) (eq : l.Perm k) : Fits k w h :=
  a.congr (bag_perm eq)

theorem Fits.one (hw : p.w ≤ w) (hh : p.h ≤ h) : Fits [p] w h :=
  Pack.one ⟨p,0,0⟩ ⟨le_rfl,le_rfl,add_le_add_right hw _,add_le_add_right hh _⟩

theorem Fits.mono (a : Fits l w h) (hw : w ≤ u) (hh : h ≤ v) : Fits l u v :=
  Pack.mono a fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.1.trans (by gcongr),hz.2.2.2.trans (by gcongr)⟩

theorem Fits.swap (a : Fits l w h) : Fits l h w :=
  Pack.swap a fun _ hz => ⟨hz.2.1,hz.1,hz.2.2.2,hz.2.2.1⟩

theorem Fits.atPos (a : Fits l w h) (x y : ℝ) : Pack l (Box x y w h) := by
  apply Pack.move a x y
  intro z hz
  rcases hz with ⟨hx,hy,hx',hy'⟩
  simp only [Box, Place.move]
  constructor
  · linarith
  refine ⟨by linarith, by linarith, by linarith⟩

theorem Pack.fromBox (a : Pack l (Box x y w h)) : Fits l w h := by
  apply a.move (-x) (-y)
  intro z hz
  rcases hz with ⟨hx,hy,hx',hy'⟩
  simp only [Box, Place.move]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Fits.side (a : Fits l x h) (b : Fits k y h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : x + y ≤ w) : Fits (l ++ k) w h := by
  apply Pack.join a (b.atPos x 0)
  · intro i j hi hj
    exact .inl (hi.2.2.1.trans (by linarith only [hj.1]))
  · intro i hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1.trans (by linarith only [hy,hw]),hi.2.2.2⟩
  · intro i hi
    exact ⟨hx.trans hi.1,hi.2.1,hi.2.2.1.trans (by linarith only [hw]),hi.2.2.2⟩

theorem Fits.above (a : Fits l w x) (b : Fits k w y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : x + y ≤ h) : Fits (l ++ k) w h :=
  (a.swap.side b.swap hx hy hh).swap

theorem Fits.row (hw : width l ≤ w) (hh : ∀ z ∈ l, z.h ≤ h) : Fits l w h := by
  induction l generalizing w with
  | nil => exact .nil
  | cons p l ih =>
    simp only [List.forall_mem_cons] at hh
    rw [width_cons] at hw
    exact Fits.side (Fits.one le_rfl hh.1) (ih le_rfl hh.2) p.wn (width_nn l) hw

theorem Fits.stack (hw : ∀ z ∈ l, z.w ≤ w) (hh : height l ≤ h) : Fits l w h := by
  have t : Fits (flat l) h w := by
    apply Fits.row (by simpa)
    intro p hp
    exact hw _ (mem_flat.mp hp)
  exact t.swap.congr (bag_flat)

end Universal
