import Universal.Short

/-! # The overflow without further large pieces -/

noncomputable section
namespace Universal

variable {P A N : Tiles} {S : Tile}

theorem Short.strip_margin (i : Short P S A N) :
    2 * area A + S.h^2/8 + 2/1000 < S.h*(q P+H-2*S.h) := by
  have h₁ : S.h - Δ - q P ≥ 0 := by rw [q_eq]; linarith only [i.gu]
  have h₂ : S.h ≤ 2*α := by unfold α; linarith only [i.half,Hlo,Whi]
  have h₃ : 0 ≤ 9/8 * (W/2+S.h) - (H-Δ) := by
    have t := i.lo
    unfold α at t
    unfold Δ
    linarith only [t,Wlo,Hhi]
  have h₄ := mul_nonneg (sub_nonneg.mpr i.half.le) h₃
  have h₅ := mul_le_mul_of_nonneg_right h₂ h₁
  have h₆ : 2*e + (W/2)^2/8 + 2/1000 < W/2 * (H-Δ-W/2) := by
    rw [e_eq,Δ]
    linarith only [Wsq,Clo,show C = W * H from rfl]
  linarith only [i.allowance,pool_le S.h,h₄,h₅,h₆]

theorem Short.alone (i : Short P S A []) (bad : Bad P S (A ++ [])) : False := by
  have crowded : H-S.h < block P (W-S.w) := by
    have hc := bad.crowded .short i.pshort.le i.fit
      (h := S.w) (l := [S.turn]) (by linarith only [i.half,i.su])
      (by simp) (by simp [add_comm])
    simpa using hc
  obtain ⟨a,b,perm,h₁,_,h₂,_⟩ := cut_height P (W-S.w)
  rw [← h₂] at crowded
  have ha : a ≠ [] := by
    intro he
    rw [he,width_nil] at crowded
    linarith only [crowded,i.uh]
  have ag := floor_area_strict ha h₁
  have hg := width_perm perm
  rw [width_append] at hg
  have budget := i.budget
  rw [← area_perm perm,area_append,Tile.area] at budget
  have hr : ∀ t ∈ b, S.h ≤ t.h ∧ t.h ≤ 1 :=
    fun t ht => i.row _ (perm.mem_iff.mp (List.mem_append_right _ ht))
  let L := W-width a
  have hs : S.w < L := by
    unfold L
    by_contra! bad
    have h : W-S.w ≤ width a := by linarith only [bad]
    have hh : 0 ≤ W-S.w := by linarith only [i.su,i.half,Wpos]
    linarith only [ag,budget,area_nn b,area_nn (A ++ []),Wsq,sq_nonneg (W-2*S.w),
      mul_le_mul_of_nonneg_right h hh,mul_le_mul_of_nonneg_left i.su S.wn]
  have hw : L-S.w < width b := by unfold L; linarith only [hg,i.cross]
  have cap : excess b S.w ≤ (L-S.w)^2/2 := by
    rw [area_eq (l := b) (z := S.w) (fun t ht => i.su.trans (hr t ht).1)] at budget
    unfold L at hw ⊢
    linarith only [budget,ag,area_nn (A ++ []),mul_lt_mul_of_pos_right hw S.wp,Wsq,
      sq_nonneg (width a-S.w),mul_le_mul_of_nonneg_left i.su S.wn]
  obtain ⟨k,r,pk,cut,_,fit,_⟩ := turn_cut hs cap
  have he := width_perm pk
  rw [width_append] at he
  have ur : S.h ≤ L-width k := by
    have hne : r ≠ [] := by
      intro h
      rw [h,width_nil] at he
      linarith only [cut,he,hw]
    obtain ⟨p,t,rfl⟩ := List.exists_cons_of_ne_nil hne
    exact (hr p (pk.mem_iff.mp (List.mem_append_right _ (by simp)))).1.trans (fit p (by simp))
  have hl : Fits (a ++ k) (width a + width k) H := by
    apply Fits.row (by rw [width_append])
    simp only [List.forall_mem_append]
    exact ⟨fun p hp => i.hbound .long _ (perm.mem_iff.mp (List.mem_append_left _ hp)),
      fun p hp => (hr p (pk.mem_iff.mp (List.mem_append_left _ hp))).2.trans Hgt.le⟩
  have stack := turned_stack fit (le_refl (width r))
  have bot := stack.above (Fits.one (p := S) (i.su.trans ur) le_rfl) (width_nn r) S.hn
    (le_refl (width r + S.h))
  have hs' : 2*area A + S.h^2/8 ≤ (H-(width r+S.h))*S.h := by
    have h := i.strip_margin
    unfold q at h
    linarith only [h,mul_lt_mul_of_pos_right crowded S.hp,congrArg (· * S.h) hg,
      congrArg (· * S.h) he,mul_nonneg (width_nn k) S.hn]
  have top := (strip_standing S.hp le_rfl
    (fun t ht => ⟨(i.small t ht).1,(i.small t ht).2.1⟩) hs').mono ur le_rfl
  have hn : 0 ≤ H-(width r+S.h) := nonneg_of_mul_nonneg_left
    (by linarith only [hs',area_nn A,sq_nonneg S.h]) S.hp
  have right := bot.above top (add_nonneg (width_nn r) S.hn) hn
    (by linarith : width r+S.h + (H-(width r+S.h)) ≤ H)
  apply bad.reject (hl.side right (add_nonneg (width_nn a) (width_nn k)) (S.hn.trans ur)
    (by unfold L; linarith))
  rw [bag_append (l := P),← bag_perm perm,bag_append (l := a) (k := b),← bag_perm pk]
  simp [add_assoc,add_comm,add_left_comm]

end Universal
