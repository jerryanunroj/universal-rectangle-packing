import Universal.Edge
import Universal.Arc

/-! # Stand both pieces above the upright overflow

Only the two-height inequality is needed to show that each fits in
height. To fit the rest in the left column we raise the reference
line by the same amount in every case. -/

noncomputable section
namespace Universal
variable {P A : Tiles} {S t k : Tile}
namespace Tests
variable (i : Tests P S A t [k])
include i

theorem tk : t.w ≤ k.w := i.least k (by simp)
theorem kb : k.w ≤ k.h := (i.bound k (by simp)).2.1
theorem bu : k.h ≤ S.h := (i.bound k (by simp)).2.2

theorem lengths : t.h < H-S.h ∧ k.h < H-S.h := by
  have h := i.two_heights
  simp only [width_cons,width_nil,area_cons,area_nil,add_zero,Tile.area] at h
  have x := mul_nonneg (sub_nonneg.mpr i.vu) i.depth_range.1
  have z : pool S.h < t.w^2 := by
    have m := mul_self_lt_mul_self dpos.le i.dt
    linarith only [m,pool_le S.h,dsq]
  have j := mul_le_mul_of_nonneg_left
    (le_max_left (S.h+(t.w+k.w)-H) (0:ℝ)) t.wn
  have r := mul_le_mul_of_nonneg_left i.tk t.wn
  constructor
  · apply lt_of_mul_lt_mul_left _ t.wn
    linarith only [h,x,z,j,r,mul_le_mul_of_nonneg_left (i.tk.trans i.kb) k.wn]
  · apply lt_of_mul_lt_mul_left _ t.wn
    linarith only [h,x,z,j,r,mul_le_mul_of_nonneg_left i.tv t.wn,
      mul_le_mul_of_nonneg_right i.tk (sub_nonneg.mpr (i.tk.trans i.kb))]

theorem cost : W*S.h + (t.w+k.w)^2/2 + excess P S.h < 1 := by
  have h := i.paid
  simp only [area_cons,area_nil,Tile.area] at h
  linarith only [h,pool_id S.h,sq_nonneg (t.w-k.w),
    mul_le_mul_of_nonneg_left i.tv t.wn,mul_le_mul_of_nonneg_left i.kb k.wn]

theorem col : t.w+k.w < W-S.h := by
  by_contra! bad
  have hn : 0 ≤ W-S.h := by linarith only [Wpos,i.half]
  linarith only [i.cost,excess_nn P S.h,sq_nonneg S.h,Wsq,mul_self_le_mul_self hn bad]

theorem two_widths : max S.w (t.w+k.w) ≤ W-S.h-depth S.h t.w ∧
    let a := (t.w+k.w)/2
    0 ≤ W-S.h-a-max a Δ-depth S.h t.w ∧ W-S.h-a-max a Δ-depth S.h t.w ≤ S.h := by
  have h₁ : 2*Δ < S.h+t.w := by
    have h := i.lo
    have d := i.dt
    unfold α at h
    unfold δ at d
    unfold Δ
    linarith only [h,d,Whi,Hlo,Chi]
  have h₂ : 2*Δ < W-S.h := by unfold Δ; linarith only [Whi,Hlo,i.half]
  have h₃ : max (2*Δ) (t.w+k.w) ≤ W-S.h-depth S.h t.w := by
    rw [le_sub_comm,depth,Y,max_le_iff]
    refine ⟨le_sub_comm.mp (max_le ?_ ?_),sub_nonneg.mpr (max_le h₂.le i.col.le)⟩
    · linarith only [h₁]
    · linarith only [i.kb,i.bu]
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp h₃
  have hy := i.depth_range
  unfold Y at hy
  refine ⟨max_le (by linarith only [i.su,hy]) h₅,?_⟩
  dsimp only
  constructor
  · rcases le_total ((t.w+k.w)/2) Δ with h|h
    · rw [max_eq_right h]
      linarith only [h,h₄]
    rw [max_eq_left h]
    linarith only [h₅]
  · linarith only [hy,i.tk,le_max_left ((t.w+k.w)/2) Δ,t.wp]

theorem raised :
    excess P (S.h+depth S.h t.w) < (W-max S.w (t.w+k.w)-(S.h+depth S.h t.w))^2/2 := by
  let a := (t.w+k.w)/2
  let y := depth S.h t.w
  let m := max a Δ
  have ha : t.w ≤ a := by unfold a;linarith only [i.tk]
  have hu : a ≤ W := by unfold a;linarith only [i.col,i.half,Wpos,S.hp]
  have d : S.h-a ≤ Δ+e/α := by linarith only [i.near_gap,i.qt,ha]
  have ca := column_price (t.wn.trans ha) hu d i.depth_range.1
    (by linarith only [i.depth_range.2.2,ha])
  have cg : gap P < a+m := by
    have g := i.qt
    rw [q_eq] at g
    linarith only [g,ha,show Δ ≤ m from le_max_right _ _]
  have delta := column_change i.gs cg i.two_widths.2.1 i.two_widths.2.2 S.hp (le_max_left _ _)
  have h : W*S.h + (S.w-gap P)*S.h + t.w*t.h + k.w*k.h + excess P S.h ≤ 1 := by
    have v := i.budget
    rw [i.pa,area_append,area_cons,area_cons,area_nil,Tile.area,Tile.area,Tile.area] at v
    unfold gap
    linarith only [v,area_nn A]
  have pav : t.w*t.h + k.w*k.h + (H-t.h)*y ≥ 2*a^2 + (H-a)*y := by
    have x := mul_nonneg (sub_nonneg.mpr i.tv) (sub_nonneg.mpr i.shorter.le)
    have z := mul_le_mul_of_nonneg_right ha i.depth_range.1
    unfold a at z ⊢
    unfold y
    linarith only [x,z,mul_le_mul_of_nonneg_left i.kb k.wn,sq_nonneg (t.w-k.w)]
  rw [show 2*a = t.w+k.w by unfold a;ring] at delta
  change 1 ≤ W*S.h + 2*a^2 + (H-a)*y + (W-S.h-a-m-y)^2/2 at ca
  unfold y at ca pav
  linarith only [ca,delta,h,pav,i.lower_slice]

end Tests
end Universal
