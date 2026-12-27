import Universal.Few

/-! # The free strip at the right wall -/

noncomputable section
namespace Universal

variable {P A R N : Tiles} {S t : Tile}

theorem Short.reach (i : Short P S A N) (hn : N ≠ []) :
    block P (W-S.h) < H-S.h := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil N hn
  have h := i.limits p hp
  have low := (big_area (p := p) ⟨h.1,h.1.trans_le h.2.2.1⟩).trans_le (le_area hp)
  have e₁ : block P (W-S.h)*Y S.h ≤ excess P S.h := by
    rw [Y,show W-2*S.h = (W-S.h)-S.h by ring]
    exact block_area P (by linarith only [i.half])
  apply lt_of_mul_lt_mul_right _ i.ym.le
  linarith only [e₁,i.paid,pool_le S.h,low]

/-- Each piece lies in the unit-wide strip along the left wall.
Any piece extending past x = W - S.h must lie above the overflow S. -/
def LeftEdge (S : Tile) (z : Place) : Prop :=
  Box 0 0 1 H z ∧ (z.x+z.w ≤ W-S.h ∨ S.w ≤ z.y)

theorem Short.edge (i : Short P S A N) (bad : Bad P S (A ++ N)) (hn : N ≠ []) (ht : Fits N (W-1) (H-S.w)) :
    False := by
  have full : Pack P (fun z => LeftEdge S z ∧ q P ≤ z.y) := by
    apply (row P).push (fun z => z.swap.invert H) (fun z => z.toTile.turn_shape)
    · intro a b h
      simp only [Apart,Place.swap,Place.invert,Tile.turn_w,Tile.turn_h] at *
      rcases h with h|h|h|h
      · exact .inr (.inr (.inr (by linarith only [h])))
      · exact .inr (.inr (.inl (by linarith only [h])))
      · exact .inl h
      · exact .inr (.inl h)
    · intro z hz
      obtain ⟨hx,hy,hw,hz,hb⟩ := hz
      simp only [LeftEdge,Box,Place.swap,Place.invert,Tile.turn_w,Tile.turn_h]
      refine ⟨⟨⟨hy.ge,by linarith only [hw,i.pshort],by linarith only [hy,(i.row _ hz).2],
        by linarith only [hx]⟩,?_⟩,by unfold q; linarith only [hw]⟩
      by_cases h : W-S.h < z.h
      · exact .inr (by linarith only [i.reach hn,hb _ h,i.su])
      · exact .inl (by linarith only [h,hy])
  have left : Pack (P ++ A) (LeftEdge S) := by
    apply full.join i.fit.swap
    · exact fun _ _ a b => .inr (.inr (.inr (by linarith only [a.2,b.2.2.2])))
    · exact fun _ h => h.1
    · intro z h
      exact ⟨⟨h.1,h.2.1,by linarith only [h.2.2.1,i.side],
          by linarith only [h.2.2.2,i.qs,i.su,i.uh]⟩,
        .inl (by linarith only [h.2.2.1,i.half])⟩
  have right := ((Fits.one (p := S) le_rfl le_rfl).swap.atPos (W-S.h) 0).union
    (ht.atPos 1 S.w) (fun _ _ h g => .inr (.inr (.inl (by linarith only [h.2.2.2,g.2.1]))))
  apply bad.reject (l := (P ++ A) ++ ([S] ++ N)) _ (by simp [add_comm,add_assoc])
  apply left.join right
  · intro a b x y
    rcases y with y|y
    · rcases x.2 with h|h
      · exact .inl (h.trans y.1)
      · exact .inr (.inr (.inr (by linarith only [h,y.2.2.2])))
    · exact .inl (by linarith only [x.1.2.2.1,y.1])
  · intro z h
    exact ⟨h.1.1,h.1.2.1,by linarith only [h.1.2.2.1,Hgt,HW],h.1.2.2.2⟩
  · intro z h
    rcases h with h|h
    · exact ⟨by linarith only [h.1,i.half,Wpos],h.2.1,
        by linarith only [h.2.2.1],by linarith only [h.2.2.2,i.su,i.uh]⟩
    · exact ⟨by linarith only [h.1],S.wn.trans h.2.1,
        by linarith only [h.2.2.1],by linarith only [h.2.2.2]⟩

namespace Tests
variable (i : Tests P S A t [])
include i

theorem one_bound : t.w*(t.h-Y S.h) ≤ pool S.h := by
  have hx := i.first
  have h := i.paid
  rw [width_cons,width_nil] at hx
  rw [area_cons,area_nil,Tile.area] at h
  have ht : H-S.h-t.w ≤ block P (W-S.h) := by linarith only [hx,i.su]
  have he : block P (W-S.h) * Y S.h ≤ excess P S.h := by
    rw [Y,show W-2*S.h = W-S.h-S.h by ring]
    exact block_area P (by linarith only [i.half])
  linarith only [mul_le_mul_of_nonneg_right ht i.ym.le,he,h]

theorem one_height : t.h ≤ H-S.w := by
  by_contra! h
  have h₁ : H/2 < S.h := by linarith only [h,i.vu,i.su]
  have h₂ : δ < t.h-Y S.h := by
    unfold Y δ
    linarith only [h,h₁,i.su,Whi,Hlo,Clo]
  linarith only [i.one_bound,pool_le S.h,dsq,mul_lt_mul i.dt h₂.le dpos t.wn]

theorem one_floor (wide : W-1 < t.w) : S.h < H/2 := by
  by_contra! h
  have h₁ : (0.414:ℝ) < t.w := by linarith only [wide,Wlo]
  have h₂ : (0.154:ℝ) < t.h-Y S.h := by unfold Y; linarith only [i.tv,h,h₁,Whi,Hlo]
  have h₃ := mul_lt_mul h₁ h₂.le (by norm_num) t.wn
  linarith only [h₃,i.one_bound,pool_le S.h,e_eq,Clo]

theorem one_room (h : W-1 < t.w) :
    block P (H-S.h) ≤ W-width [S,t] := by
  by_contra! hc
  have hu := i.one_floor h
  have hx := i.first
  simp only [width_cons,width_nil,add_zero] at hc hx
  have he := block_slice P (by linarith only [hu] : S.h ≤ H-S.h)
  have hg := block_slice P (by linarith only [HW] : H-S.h ≤ W-S.h)
  have he' : (H-S.h-t.w)*Y S.h + Δ*(H-2*S.h) ≤ excess P S.h := by
    unfold Y Δ
    linarith only [he,hg,excess_nn P (W-S.h),
      mul_le_mul_of_nonneg_right (show H-S.h-t.w ≤ block P (W-S.h) by linarith only [hx,i.su])
        (by linarith only [HW] : 0 ≤ (W-S.h)-(H-S.h)),
      mul_le_mul_of_nonneg_right (show W-S.h-t.w ≤ block P (H-S.h) by linarith only [hc,i.su])
        (by linarith only [hu] : 0 ≤ (H-S.h)-S.h)]
  have b := i.paid
  rw [area_cons,area_nil,Tile.area] at b
  have price : t.w*(t.w-Y S.h)+Δ*(H-2*S.h) ≤ pool S.h := by
    linarith only [he',b,mul_le_mul_of_nonneg_left i.tv t.wn]
  have rate : 0 ≤ t.w+(W-1)-Y S.h := by
    unfold Y
    have t' := i.lo
    unfold α at t'
    linarith only [t',Whi,Hlo,Wlo,h]
  have low : (W-1)*(W-1-Y S.h)+Δ*(H-2*S.h) ≤ pool S.h :=
    by linarith only [price,mul_nonneg (sub_nonneg.mpr h.le) rate]
  rw [pool_eq, e_eq, Y, Δ] at low
  linarith only [low,Wsq,Hsq,show C = W*H from rfl,Clo,Whi,sq_nonneg (S.h-1/2)]

theorem one (bad : Bad P S (A ++ [t])) : False := by
  rcases le_or_gt t.w (W-1) with h|h
  · exact i.edge bad (by simp) (Fits.one h i.one_height)
  have hu := i.one_floor h
  have sm : Fits A (W-width P) S.h :=
    i.fit.mono (by unfold q; linarith only [HW]) le_rfl
  have hc := bad.crowded .long i.pw sm (l := [S,t]) (h := S.h) (by linarith only [hu])
    (by simp [i.vu]) (by simp)
  exact not_lt.mpr (i.one_room h) hc

end Tests
end Universal
