import Universal.Profiles

/-! # Two opposing stacks

An interval of bad lines in the original column would be longer
than the entire marked set. The lower stack may lose any pieces. -/

noncomputable section
namespace Universal

variable {P N R G : Tiles} {Z a b L : ℝ} {p : Tile}

theorem clear_line (ha : span P N Z < a) (hp : p ∈ N)
    (hw : span P N Z < p.w) (hu : p.w ≤ Z) :
    ∃ y, 0 < y ∧ p.w-a < y ∧ y < p.w ∧ block P (Z-y) + over N y < H := by
  by_contra! h
  have cost : p.w-max 0 (p.w-a) ≤ span P N Z := by
    apply marks_bound
    intro y hy hk
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hy
    exact ⟨h₁,hk.trans_le hu,p.hp.trans_le (over_ge hp hk),h y h₁ h₂ hk⟩
  rcases le_total 0 (p.w-a) with ha'|ha'
  · rw [max_eq_right ha'] at cost
    linarith only [cost,ha]
  rw [max_eq_left ha'] at cost
  linarith only [cost,hw]

theorem free_width (h : ∀ y, b < y → H < block P (Z-y))
    (hp : p ∈ N) (hu : p.w ≤ Z) (hb : 0 ≤ b) :
    p.w ≤ b + span P N Z := by
  apply sub_le_iff_le_add'.mp
  apply marks_bound
  intro y hy hk
  have hh := p.hp.trans_le (over_ge hp hk)
  exact ⟨hb.trans_lt hy,hk.trans_le hu,hh,by linarith only [h y hy,hh]⟩

/-- The upper edge is measured from the right, the lower one from the
left. The second inequality protects the optional gap of width L. -/
def Ceiling (R : Tiles) (D L : ℝ) (z : Place) :=
  Box 0 0 D H z ∧ L ≤ z.x ∧ block R z.x ≤ z.y

theorem slide (sub : ∀ x, block R x ≤ block P x)
    (ha : span P N Z < a) (small : ∀ p ∈ N, span P N Z < p.w ∧ p.w ≤ Z)
    (left : ∀ p ∈ N, L + p.w ≤ Z+a) :
    Pack N (Ceiling R (Z+a) L) := by
  have h := row (flat N)
  have mid : Pack N (fun z => z.toTile ∈ N ∧ z.x = 0 ∧ 0 ≤ z.y ∧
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

def Floor (R : Tiles) (D : ℝ) (z : Place) :=
  Box 0 0 D H z ∧ z.y + z.h ≤ width R ∧
  ∀ x, x < z.x + z.w → z.y + z.h ≤ block R x

theorem bottom (hw : ∀ p ∈ R, p.h ≤ Z) (hh : width R ≤ H) : Pack R (Floor R Z) := by
  apply (row R).swap
  intro z hz
  obtain ⟨hx,hy,hw',hp,hreach⟩ := hz
  simp only [Floor,Box,Place.swap,Tile.turn_w,Tile.turn_h,zero_add]
  exact ⟨⟨hy.ge,hx,by linarith only [hy,hw _ hp],hw'.trans hh⟩,hw',
    fun x h => hreach x (by linarith only [hy,h])⟩

theorem oppose (lo : Pack R (Floor R Z)) (hi : Pack N (Ceiling R Z L))
    (left : Fits G L (H-width R)) (hl : L ≤ Z) : Fits (R ++ G ++ N) Z H := by
  have g := left.atPos 0 (width R)
  have both := lo.union g (fun _ _ i j => .inr (.inr (.inl (i.2.1.trans j.2.1))))
  apply both.join hi
  · intro i j hl hr
    rcases hl with h|h
    · rcases le_or_gt (i.x+i.w) j.x with h₁|h₁
      · exact .inl h₁
      · exact .inr (.inr (.inl ((h.2.2 _ h₁).trans hr.2.2)))
    exact .inl (by linarith only [h.2.2.1,hr.2.1])
  · intro i hi
    rcases hi with h|h
    · exact h.1
    · exact ⟨h.1,(width_nn R).trans h.2.1,by linarith only [h.2.2.1,hl],
      by linarith only [h.2.2.2]⟩
  · exact fun _ h => h.1

theorem sliding_stacks (sub : ∀ x, block R x ≤ block P x)
    (ha : span P N Z < a) (small : ∀ p ∈ N, span P N Z < p.w ∧ p.w ≤ Z)
    (hw : ∀ p ∈ R, p.h ≤ Z+a) (hh : width R ≤ H) :
    Fits (R ++ N) (Z+a) H := by
  have h : 0 ≤ a := (span_nn _ _ _).trans ha.le
  have g := slide sub ha small (L := 0)
    (fun p hp => by linarith only [(small p hp).2,h])
  apply (bottom hw hh).join g
  · intro i j hi hj
    rcases le_or_gt (i.x+i.w) j.x with h₁|h₁
    · exact .inl h₁
    · exact .inr (.inr (.inl ((hi.2.2 _ h₁).trans hj.2.2)))
  · exact fun _ h => h.1
  · exact fun _ h => h.1

/-- A reserve of one full strip and one half strip can be assigned
to two gaps in either order. -/
theorem two_gaps {A B : Tiles} {x y g : ℝ} (hg : 0 ≤ g)
    (hA : Fits A L (g/2)) (hB : Fits B L g) (hxy : 2*g ≤ x+y) :
    ∃ U V : Tiles, bag (U ++ V) = bag (A ++ B) ∧ Fits U L x ∧ Fits V L y := by
  rcases le_total x y with hx|hx
  · rcases le_total (g/2) x with h|h
    · exact ⟨A,B,rfl,hA.mono le_rfl h,hB.mono le_rfl (by linarith)⟩
    · exact ⟨[],A ++ B,rfl,.nil,hA.above hB (by linarith) hg (by linarith)⟩
  · rcases le_total (g/2) y with h|h
    · exact ⟨B,A,by simp [add_comm],hB.mono le_rfl (by linarith),hA.mono le_rfl h⟩
    · exact ⟨A ++ B,[],by simp,hA.above hB (by linarith) hg (by linarith),.nil⟩

end Universal
