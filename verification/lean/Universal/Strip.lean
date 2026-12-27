import Universal.Shelves

/-! # Packing a strip

The stacking step uses the full physical width. Only the narrow pieces
need the smaller shelf width. This is useful for very long gaps. -/

noncomputable section
namespace Universal

variable {l : Tiles} {b r u : ℝ}

theorem side_area (h : ∀ p ∈ l, b ≤ p.w) : height l * b ≤ area l := by
  have t := floor_area (l := flat l) (s := b) (fun p hp => h _ (mem_flat.mp hp))
  simpa only [width_flat,area_flat] using t

theorem strip_narrow (hr : 0 < r) (h : ∀ p ∈ l, p.h ≤ p.w ∧ p.w ≤ r/2)
    (target : 2 * area l + r^2/8 ≤ b*r) : Fits l r b := by
  obtain ⟨a,perm,order⟩ := sorted Tile.h l
  have t : ∀ p ∈ a, p.h ≤ p.w ∧ p.w ≤ r/2 := fun p hp => h _ (perm.mem_iff.mp hp)
  rw [← area_perm perm] at target
  apply Fits.perm _ perm
  cases a with
  | nil => exact .nil
  | cons p l =>
    simp only [List.forall_mem_cons] at t
    rcases shelves [] r (b+r/2) (r/2) p l order (fun q hq => (t.2 q hq).2) with pack|fail
    · refine Pack.fromBox (x := 0) (y := r/2) (pack.mono ?_)
      intro i hi
      rw [Free, block_nil] at hi
      exact ⟨hi.1,hi.2.1,by simpa using hi.2.2.1,by linarith only [hi.2.2.2]⟩
    have g := shelf_bound fail t.1.2 (by linarith) (by simp)
    rw [area_nil,width_nil] at g
    linarith only [g,target,mul_le_mul_of_nonneg_right t.1.1 p.hn,sq_nonneg (p.h-r/4)]

theorem strip (hr : 0 < r) (hu : r ≤ u) (h : ∀ p ∈ l, p.h ≤ p.w ∧ p.w ≤ u)
    (target : 2 * area l + r^2/8 ≤ b*r) : Fits l u b := by
  obtain ⟨a,c,hperm,ha,hc⟩ := split (fun t => r/2 ≤ t.w) l
  rw [← area_perm hperm,area_append] at target
  have left : 2 * area c + r^2/8 ≤ (b-height a)*r := by
    linarith only [target, side_area ha]
  have pos : 0 ≤ b-height a := nonneg_of_mul_nonneg_left
    (by linarith only [left,area_nn c,sq_nonneg r]) hr
  have top : Fits c u (b - height a) :=
    (strip_narrow hr (fun t ht =>
      ⟨(h t (hperm.mem_iff.mp (List.mem_append_right _ ht))).1,
       (lt_of_not_ge (hc t ht)).le⟩) left).mono hu le_rfl
  have bot : Fits a u (height a) :=
    .stack (fun t ht => (h t (hperm.mem_iff.mp (List.mem_append_left _ ht))).2) le_rfl
  exact (bot.above top (height_nn a) pos (by linarith : height a + (b-height a) ≤ b)).perm hperm

theorem strip_standing (hr : 0 < r) (hu : r ≤ u)
    (h : ∀ p ∈ l, p.w ≤ p.h ∧ p.h ≤ u)
    (target : 2 * area l + r^2/8 ≤ b*r) : Fits l u b := by
  have g : Fits (flat l) u b := strip hr hu
    (fun p hp => h p.turn (mem_flat.mp hp)) (by rwa [area_flat])
  exact g.congr bag_flat

theorem strip_bound (hu : 0 < u) (h : ∀ p ∈ l, p.w ≤ p.h ∧ p.h ≤ u) :
    Fits l u (2 * area l / u + u/8) := by
  apply strip_standing hu le_rfl h
  rw [add_mul, div_mul_cancel₀ _ hu.ne']
  exact le_of_eq (by ring)

end Universal
