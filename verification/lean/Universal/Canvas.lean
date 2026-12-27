import Universal.Padding
import Universal.Layout

/-! # Data-bearing placements

The output is a concrete list of positions. Only the logical
specification forgets order and orientation. Joining two drawings
copies the left operand. A move or a reflection makes a single pass. -/

noncomputable section
namespace Universal.Alg

structure Canvas (l : Tiles) (R : Zone) where
  data : List Place
  shapes : bag (data.map Place.toTile) = bag l
  disjoint : data.Pairwise Apart
  inside : ∀ z ∈ data, R z

def Plan (l : Tiles) (w h : ℝ) := Canvas l (Box 0 0 w h)

variable {l k : Tiles} {p : Tile} {R S T : Zone} {x y w h u v : ℝ}

def Canvas.nil : Canvas [] R :=
  ⟨[], rfl, .nil, by simp⟩

def Canvas.one (a : Place) (ha : R a) : Canvas [a.toTile] R :=
  ⟨[a], rfl, by simp, by simpa⟩

def Canvas.congr (a : Canvas l R) (eq : bag l = bag k) : Canvas k R := by
  exact ⟨a.data,a.shapes.trans eq,a.disjoint,a.inside⟩

def Canvas.perm (a : Canvas l R) (eq : l.Perm k) : Canvas k R := a.congr (bag_perm eq)

def Canvas.mono (a : Canvas l R) (ht : ∀ z, R z → T z) : Canvas l T := by
  exact ⟨a.data,a.shapes,a.disjoint,fun z hz => ht z (a.inside z hz)⟩

def Canvas.join (a : Canvas l R) (b : Canvas k S)
    (sep : ∀ i j, R i → S j → Apart i j)
    (left : ∀ i, R i → T i) (right : ∀ j, S j → T j) : Canvas (l ++ k) T := by
  refine ⟨a.data ++ b.data, by rw [List.map_append, bag_append, a.shapes, b.shapes, bag_append],
    List.pairwise_append.mpr ⟨a.disjoint,b.disjoint,
      fun i hi j hj => sep i j (a.inside i hi) (b.inside j hj)⟩, ?_⟩
  intro z hz
  rcases List.mem_append.mp hz with h'|h'
  · exact left z (a.inside z h')
  · exact right z (b.inside z h')

def Canvas.union (a : Canvas l R) (b : Canvas k S)
    (sep : ∀ i j, R i → S j → Apart i j) : Canvas (l ++ k) (fun i => R i ∨ S i) :=
  a.join b sep (fun _ => Or.inl) (fun _ => Or.inr)

def Canvas.push (a : Canvas l R) (f : Place → Place)
    (same : ∀ z, (f z).toTile.shape = z.toTile.shape)
    (sep : ∀ i j, Apart i j → Apart (f i) (f j))
    (sub : ∀ z, R z → T (f z)) : Canvas l T := by
  refine ⟨a.data.map f, ?_, List.pairwise_map.mpr (a.disjoint.imp (sep _ _)), ?_⟩
  · rw [← a.shapes]
    simp only [bag, List.map_map, Function.comp_def, same]
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact sub _ (a.inside _ hp)

def Canvas.move (a : Canvas l R) (x y : ℝ)
    (sub : ∀ z, R z → T (z.move x y)) : Canvas l T := by
  apply a.push (fun z => z.move x y) (fun _ => rfl) _ sub
  intro i j hij
  simp only [Apart, Place.move] at *
  rcases hij with h|h|h|h
  · exact .inl (by linarith only [h])
  · exact .inr (.inl (by linarith only [h]))
  · exact .inr (.inr (.inl (by linarith only [h])))
  · exact .inr (.inr (.inr (by linarith only [h])))

def Canvas.swap (a : Canvas l R)
    (sub : ∀ z, R z → T z.swap) : Canvas l T := by
  apply a.push Place.swap (fun z => z.toTile.turn_shape) _ sub
  intro i j hij
  simp only [Apart, Place.swap, Tile.turn_h, Tile.turn_w] at *
  tauto

def Canvas.reflect (a : Canvas l R) (w h : ℝ)
    (sub : ∀ z, R z → T (z.reflect w h)) : Canvas l T := by
  apply a.push (fun z => z.reflect w h) (fun _ => rfl) _ sub
  intro i j hij
  simp only [Apart, Place.reflect] at *
  rcases hij with h|h|h|h
  · exact .inr (.inl (by linarith only [h]))
  · exact .inl (by linarith only [h])
  · exact .inr (.inr (.inr (by linarith only [h])))
  · exact .inr (.inr (.inl (by linarith only [h])))

def Canvas.invert (a : Canvas l R) (h : ℝ)
    (sub : ∀ z, R z → T (z.invert h)) : Canvas l T := by
  apply a.push (fun z => z.invert h) (fun _ => rfl) _ sub
  intro i j hij
  simp only [Apart, Place.invert] at *
  rcases hij with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (by linarith only [h])))
  · exact .inr (.inr (.inl (by linarith only [h])))

def Plan.nil : Plan [] w h := Canvas.nil

def Plan.congr (a : Plan l w h) (eq : bag l = bag k) : Plan k w h :=
  Canvas.congr a eq
def Plan.perm (a : Plan l w h) (eq : l.Perm k) : Plan k w h :=
  a.congr (bag_perm eq)

def Plan.one (hw : p.w ≤ w) (hh : p.h ≤ h) : Plan [p] w h :=
  Canvas.one ⟨p,0,0⟩ ⟨le_rfl,le_rfl,add_le_add_right hw _,add_le_add_right hh _⟩

def Plan.mono (a : Plan l w h) (hw : w ≤ u) (hh : h ≤ v) : Plan l u v :=
  Canvas.mono a fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.1.trans (by gcongr),hz.2.2.2.trans (by gcongr)⟩

def Plan.swap (a : Plan l w h) : Plan l h w :=
  Canvas.swap a fun _ hz => ⟨hz.2.1,hz.1,hz.2.2.2,hz.2.2.1⟩

def Plan.atPos (a : Plan l w h) (x y : ℝ) : Canvas l (Box x y w h) := by
  apply Canvas.move a x y
  intro z hz
  rcases hz with ⟨hx,hy,hx',hy'⟩
  simp only [Box, Place.move]
  constructor
  · linarith
  refine ⟨by linarith, by linarith, by linarith⟩

def Canvas.fromBox (a : Canvas l (Box x y w h)) : Plan l w h := by
  apply a.move (-x) (-y)
  intro z hz
  rcases hz with ⟨hx,hy,hx',hy'⟩
  simp only [Box, Place.move]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

def Plan.side (a : Plan l x h) (b : Plan k y h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : x + y ≤ w) : Plan (l ++ k) w h := by
  apply Canvas.join a (b.atPos x 0)
  · intro i j hi hj
    exact .inl (hi.2.2.1.trans (by linarith only [hj.1]))
  · intro i hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1.trans (by linarith only [hy,hw]),hi.2.2.2⟩
  · intro i hi
    exact ⟨hx.trans hi.1,hi.2.1,hi.2.2.1.trans (by linarith only [hw]),hi.2.2.2⟩

def Plan.above (a : Plan l w x) (b : Plan k w y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : x + y ≤ h) : Plan (l ++ k) w h :=
  (a.swap.side b.swap hx hy hh).swap


theorem Canvas.pack (a : Canvas l R) : Pack l R :=
  ⟨a.data,a.shapes,a.disjoint,a.inside⟩

theorem Canvas.length (a : Canvas l R) : a.data.length = l.length := by
  have t := congrArg Multiset.card a.shapes
  simpa [bag] using t

def Plan.output (a : Plan l w h) : Canvas l (Box 0 0 w h) := a

theorem Plan.fits (a : Plan l w h) : Fits l w h := a.output.pack

/-- Place the actual rectangles, using their reserved widths to advance. -/
def line (s : Items) (x y h : ℝ) (ok : ∀ p ∈ pads s, p.h ≤ h) :
    Canvas (raw s) (Box x y (width (pads s)) h) := by
  match s with
  | [] => exact .nil
  | i :: s =>
    have g := List.forall_mem_cons.mp ok
    let a := Canvas.one (R := fun z => z = (⟨i.p,x,y⟩ : Place)) ⟨i.p,x,y⟩ rfl
    let b := line s (x+i.q.w) y h g.2
    refine Canvas.join a b ?_ ?_ ?_
    · rintro p q rfl hq
      exact .inl ((add_le_add_right i.wide _).trans hq.1)
    · rintro p rfl
      simp only [Box,pads_cons,width_cons]
      exact ⟨le_rfl,le_rfl,add_le_add_right
        (i.wide.trans (le_add_of_nonneg_right (width_nn _))) _,add_le_add_right (i.high.trans g.1) _⟩
    · intro p hp
      rw [pads_cons,width_cons]
      exact ⟨(le_add_of_nonneg_right i.q.wn).trans hp.1,hp.2.1,
        hp.2.2.1.trans (by rw [add_assoc]),hp.2.2.2⟩

def Plan.row (hw : width l ≤ w) (hh : ∀ z ∈ l, z.h ≤ h) : Plan l w h := by
  let a := line (l.map unchanged) 0 0 h (by rwa [pads_unchanged])
  exact (Plan.mono a (by rwa [pads_unchanged]) le_rfl).congr (by rw [raw_unchanged])

def Plan.stack (hw : ∀ z ∈ l, z.w ≤ w) (hh : height l ≤ h) : Plan l w h := by
  let t : Plan (flat l) h w := by
    apply Plan.row (by simpa)
    intro p hp
    exact hw _ (mem_flat.mp hp)
  exact t.swap.congr bag_flat

end Universal.Alg
