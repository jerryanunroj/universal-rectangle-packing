import Universal.LongStart

/-! # The two opposing stacks, with a partially ordered lower stack -/

noncomputable section
namespace Universal.Alg

variable {P N R G : Tiles} {Z a L : ℝ} {M : Model} {n : ℕ}

def slideTop (sorted : Bands (flat N) ((flat N).map Tile.h)) (sub : ∀ x, block R x ≤ block P x)
    (ha : span P N Z < a) (small : ∀ p ∈ N, span P N Z < p.w ∧ p.w ≤ Z)
    (left : ∀ p ∈ N, L + p.w ≤ Z+a) :
    Canvas N (Ceiling R (Z+a) L) := by
  let h := sortedRow sorted
  have mid : Canvas N (fun z => z.toTile ∈ N ∧ z.x = 0 ∧ 0 ≤ z.y ∧
      ∀ y, y < z.w → z.y+z.h ≤ over N y) := by
    apply (h.congr bag_flat).swap
    intro z hz
    refine ⟨mem_flat.mp hz.2.2.2.1,hz.2.1,hz.1,fun y hy => ?_⟩
    rw [← block_flat]
    exact hz.2.2.2.2 y hy
  apply mid.reflect (Z+a) H
  intro z hz
  obtain ⟨hp,hx,hy,hreach⟩ := hz
  obtain ⟨hv,hu⟩ := small z.toTile hp
  obtain ⟨y,_,h₁,h₂,h₃⟩ := clear_line ha hp hv hu
  have lim := hreach y h₂
  have hit := (sub (Z+a-z.x-z.w)).trans
    (block_anti P (show Z-y ≤ Z+a-z.x-z.w by linarith only [hx,h₁]))
  have hn := block_nn R (Z+a-z.x-z.w)
  have hpos : 0 ≤ a := (span_nn _ _ _).trans ha.le
  simp only [Ceiling,Box,Place.reflect]
  exact ⟨⟨by linarith only [hx,hu,hpos],by linarith only [lim,h₃,hit,hn],
    by linarith only [hx],by linarith only [hy]⟩,
    by linarith only [hx,left z.toTile hp],by linarith only [lim,h₃,hit]⟩


def Lower (R : Tiles) (D : ℝ) (levels : List ℝ) (z : Place) :=
  Box 0 0 D H z ∧ z.y + z.h ≤ width R ∧
  ∀ x ∈ levels, x < z.x + z.w → z.y + z.h ≤ block R x

def lower (levels : List ℝ) (hw : ∀ p ∈ R, p.h ≤ Z) (hh : width R ≤ H) : Canvas R (Lower R Z levels) := by
  apply (tierBands levels R hw).swap
  intro z hz
  obtain ⟨hx,hy,hw',hp,hreach⟩ := hz
  simp only [Lower,Box,Place.swap,Tile.turn_w,Tile.turn_h,zero_add]
  exact ⟨⟨hy.ge,hx,by linarith only [hy,hp],hw'.trans hh⟩,hw',
    fun x mem h => hreach x mem (by linarith only [hy,h])⟩

def oppose (hi : Canvas N (Ceiling R Z L)) (lo : Canvas R (Lower R Z (hi.data.map Place.x)))
    (left : Plan G L (H-width R)) (hl : L ≤ Z) : Plan (R ++ G ++ N) Z H := by
  have g := left.atPos 0 (width R)
  have both := lo.union g (fun _ _ i j => .inr (.inr (.inl (i.2.1.trans j.2.1))))
  apply both.join hi.attach
  · intro i j hl hr
    rcases hl with h|h
    · rcases le_or_gt (i.x+i.w) j.x with h₁|h₁
      · exact .inl h₁
      · exact .inr (.inr (.inl ((h.2.2 _ (List.mem_map_of_mem hr.2) h₁).trans hr.1.2.2)))
    exact .inl (by linarith only [h.2.2.1,hr.1.2.1])
  · intro i hi
    rcases hi with h|h
    · exact h.1
    · exact ⟨h.1,(width_nn R).trans h.2.1,by linarith only [h.2.2.1,hl],
      by linarith only [h.2.2.2]⟩
  · exact fun _ h => h.1.1


structure Allocation (A B : Tiles) (L x y : ℝ) where
  u : Tiles
  v : Tiles
  eq : bag (u ++ v) = bag (A ++ B)
  low : Plan u L x
  high : Plan v L y

def allocate {A B : Tiles} {x y g : ℝ} (hg : 0 ≤ g)
    (hA : Plan A L (g/2)) (hB : Plan B L g) (hxy : 2*g ≤ x+y) :
    Allocation A B L x y := by
  if hx : x ≤ y then
    if h : g/2 ≤ x then exact ⟨A,B,rfl,hA.mono le_rfl h,hB.mono le_rfl (by linarith)⟩
    else exact ⟨[],A ++ B,rfl,.nil,hA.above hB (by linarith) hg (by linarith)⟩
  else
    if h : g/2 ≤ y then exact ⟨B,A,by simp [add_comm],hB.mono le_rfl (by linarith),hA.mono le_rfl h⟩
    else exact ⟨A ++ B,[],by simp,hA.above hB (by linarith) hg (by linarith),.nil⟩


def opposing (M : Model) (n : ℕ) (R N : Tiles) (Z a L : ℝ)
    (sub : ∀ x, block R x ≤ block P x)
    (ha : span P N Z < a) (small : ∀ p ∈ N, span P N Z < p.w ∧ p.w ≤ Z)
    (left : ∀ p ∈ N, L + p.w ≤ Z+a)
    (hw : ∀ p ∈ R, p.h ≤ Z+a) (hh : width R ≤ H)
    (low : Plan G L (H-width R)) (hl : L ≤ Z+a)
    (hs : Few N) (hn : N.length ≤ n) (hr : R.length ≤ n) :
    Job M n 3 (Plan (R ++ G ++ N) (Z+a) H) := by
  let v := bands (flat N) ((flat N).map Tile.h)
  let hi := slideTop v sub ha small left
  let lo := lower (hi.data.map Place.x) hw hh
  have sv : (flat N).length = N.length := List.length_map _
  let b := v.bill (M := M) (sv.trans_le hn)
    (by rw [List.length_map,sv];exact hs)
  let c := (bands R (hi.data.map Place.x)).bill (M := M) hr
    (by rw [List.length_map,hi.length];exact hs)
  exact ⟨oppose hi lo low hl,(b.plus c).plus (.scans M n 60)⟩

end Universal.Alg
