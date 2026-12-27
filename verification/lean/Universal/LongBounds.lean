import Universal.Allowance

/-! # The estimates for the longer base -/

noncomputable section
namespace Universal

def Z (F : Tile) := H-F.w
def dist (P : Tiles) := width P-H
def allowance (P : Tiles) (S F : Tile) :=
  eta P S F W H - (S.h-F.h)*gap P

theorem gap_dist (P : Tiles) : gap P = Δ - dist P := by unfold gap Δ dist; ring

theorem long_root {m : ℝ} (h : 0 < e - 3*(m-W/3)^2) : m < H/2 := by
  by_contra! bad
  have h₀ : 0 ≤ H/2-W/3 := by linarith only [Hlo,Whi]
  rw [e_eq] at h
  linarith only [h,mul_self_le_mul_self h₀ (by linarith only [bad] : H/2-W/3 ≤ m-W/3),
    Hsq,Wsq,show C = W*H from rfl]

theorem long_identity (m : ℝ) :
    (m-Δ)^2 - (e-3*(m-W/3)^2) = 4*(m-(W+Δ)/4)^2 := by
  rw [e_eq,Δ]
  linarith only [Wsq,Hsq,show C = W*H from rfl]

theorem second_block_price (m d : ℝ) :
    e - 3*(m-W/3)^2 - d*m < (Δ-d)*(2*(Δ-d)-(H-2*m)) := by
  rw [e_eq,Δ]
  have h : 0 < (60*C-97)/69 := by linarith only [Clo]
  linarith only [h,Hsq,Wsq,show C = W*H from rfl,
    sq_nonneg (m-H/3-d/6),sq_nonneg (d-(24*W-28*H)/23)]

theorem allowance_eq (P : Tiles) (S F : Tile) :
    allowance P S F = e - 3*((S.h+F.w)/2-W/3)^2 - (S.h-F.w)^2/4 -
      Δ*(S.h-F.w) - dist P * F.w - (F.w-gap P)*(F.h-F.w) := by
  rw [allowance,long_formula,gap_dist,dist]
  ring

variable {P T R : Tiles} {S F : Tile} {d : ℝ}

theorem positive_depth (i : Start P S T) (p : H < width P) (f : Leader S T F)
    (h : 0 < eta P S F W H) : S.h < Z F := by
  rw [long_formula] at h
  have hs := (i.tail _ f.mem).1
  have a : 0 < e - 3*((S.h+F.w)/2-W/3)^2 := by
    linarith only [h,sq_nonneg (S.h-F.w),mul_nonneg (sub_nonneg.mpr p.le) S.hn,
      mul_nonneg F.wn (sub_nonneg.mpr hs)]
  unfold Z
  linarith only [long_root a]

structure Long (P : Tiles) (S : Tile) (T : Tiles) (F : Tile) (R : Tiles) (d : ℝ) : Prop
    extends Start P S T where
  wide : H < width P
  lead : Leader S T F
  perm : (F :: R).Perm (S :: T)
  crash : ∃ Q : Tiles, Q.Perm R ∧ Crash P W S.h (Z F) F.h (flat Q)
  dp : 0 < d
  root : d^2 = allowance P S F

theorem Bad.long (i : Bad P S T) (p : H < width P) : ∃ F R d, Long P S T F R d := by
  obtain ⟨F,f⟩ := find_leader S T
  obtain ⟨R,perm,hs,_,fail⟩ := i.test f .long i.pw
  have hz := positive_depth i.toStart p f (i.initial_eta f .long i.pw)
  have pos : 0 < allowance P S F := by
    have h := i.saving (a := []) f hz perm hs fail
    rw [area_nil] at h
    unfold allowance
    linarith only [h,excess_nn P (H-F.w),
      mul_le_mul_of_nonneg_left i.gs.le (sub_nonneg.mpr (i.tail _ f.mem).2)]
  exact ⟨F,R,Real.sqrt (allowance P S F),i.toStart,p,f,perm,⟨R,.refl _,fail⟩,Real.sqrt_pos.mpr pos,
    Real.sq_sqrt pos.le⟩

namespace Long
variable (i : Long P S T F R d)
include i

theorem hpos : 0 < eta P S F W H := by
  obtain ⟨Q,perm,fail⟩ := i.crash
  have h := shelf_bound (p := F.turn) (D := H) fail
    (i.tail _ i.lead.mem).2 (i.side.trans_lt (Hgt.trans HW)) (fun p hp => (i.row _ hp).1)
  have ha := area_perm ((perm.cons F).trans i.perm)
  simp only [area_cons,area_flat,Tile.turn_w,Tile.turn_h,Tile.turn_area] at h ha
  unfold eta
  linarith only [i.budget,h,ha]
theorem uh : S.h < Z F := positive_depth i.toStart i.wide i.lead i.hpos
theorem dh : Δ < F.w := i.high i.lead i.hpos
theorem hw : F.w ≤ F.h := (i.tail _ i.lead.mem).1
theorem wu' : F.h ≤ S.h := (i.tail _ i.lead.mem).2
theorem hu : F.w ≤ S.h := i.hw.trans i.wu'
theorem gh : gap P < F.w := i.gs.trans_le (i.lead.top S (by simp))
theorem du : Δ < S.h := i.dh.trans_le i.hu
theorem zhalf : H/2 < Z F := by
  have h := i.uh
  unfold Z at *
  linarith only [h,i.hu]
theorem dx : 0 < dist P := sub_pos.mpr i.wide
theorem gsmall : gap P < Δ := by rw [gap_dist]; linarith only [i.dx]
theorem rem : ∀ p ∈ R, p.w ≤ p.h ∧ p.h ≤ S.h :=
  fun p h => i.tail p (i.perm.mem_iff.mp (.tail _ h))

theorem target : eta P S F W H - (S.h-F.h)*S.w ≤ d^2 := by
  rw [i.root,allowance]
  linarith only [mul_le_mul_of_nonneg_left i.gs.le (sub_nonneg.mpr i.wu')]

theorem cap : eta P S F W H ≤ (gap P)^2/2 := by
  rw [long_formula,gap_dist]
  change e - _ - _ - dist P*S.h - _ ≤ _
  unfold e
  linarith only [sq_nonneg ((S.h+F.w)/2-W/3),sq_nonneg (S.h-F.w),sq_nonneg (dist P),
    mul_le_mul_of_nonneg_left i.du.le i.dx.le,mul_nonneg F.wn (sub_nonneg.mpr i.hw)]

theorem envelope : d^2 ≤ e-Δ*(S.h-F.w+dist P) := by
  rw [i.root,allowance_eq]
  linarith only [sq_nonneg ((S.h+F.w)/2-W/3),sq_nonneg (S.h-F.w),
    mul_le_mul_of_nonneg_left i.dh.le i.dx.le,
    mul_nonneg (sub_nonneg.mpr i.gh.le) (sub_nonneg.mpr i.hw)]

theorem total : S.h-F.w+dist P < Δ/2 := by
  apply lt_of_mul_lt_mul_left _ Dpos.le
  have h := i.envelope
  unfold e at h
  linarith only [h,sq_pos_of_pos i.dp]

theorem twice_dist : 2*dist P < Δ := by linarith only [i.total,i.hu]

theorem square : 2*d^2 ≤ (gap P - (S.h-F.w))^2 := by
  have h := i.envelope
  unfold e at h
  rw [gap_dist]
  linarith only [h,sq_nonneg (S.h-F.w+dist P)]

theorem length : d < gap P - (S.h-F.w) := by
  have h₁ : 0 < gap P - (S.h-F.w) := by rw [gap_dist]; linarith only [i.total,Dpos]
  nlinarith only [h₁,i.square,i.dp]

theorem dg : d < gap P := by linarith only [i.length,i.hu]
theorem gp : 0 < gap P := i.dp.trans i.dg

theorem height_bound : d ≤ F.w-Δ := by
  rcases le_or_gt F.w (2*Δ) with h|h
  · have he := long_identity ((S.h+F.w)/2)
    have ht := i.root
    rw [allowance_eq] at ht
    have hsq : d^2 ≤ (F.w-Δ)^2 := by
      linarith only [he,ht,sq_nonneg ((S.h+F.w)/2-(W+Δ)/4),
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr i.hu),
        mul_nonneg i.dx.le F.wn,mul_nonneg (sub_nonneg.mpr i.gh.le) (sub_nonneg.mpr i.hw)]
    nlinarith only [hsq,i.dp,i.dh]
  linarith only [h,i.dg,i.gsmall]

theorem gap_ok : Gap (gap P) S.h d := by
  have h₁ : 0 ≤ gap P - (S.h-F.w) := (i.dp.trans i.length).le
  exact ⟨i.dp,i.gp,i.square.trans (by
    rw [sq,sq]
    exact mul_self_le_mul_self h₁ (by linarith only [i.hu])),
    by linarith only [i.height_bound,i.gsmall,i.hu]⟩

theorem block_cost : eta P S F W H < gap P * (2*gap P - (Z F-S.h)) := by
  rw [long_formula,gap_dist,Z]
  change e - _ - _ - dist P*S.h - _ < _
  linarith only [second_block_price ((S.h+F.w)/2) (dist P),
    mul_nonneg i.dx.le (sub_nonneg.mpr i.hu),mul_nonneg F.wn (sub_nonneg.mpr i.hw),
    sq_nonneg (S.h-F.w)]

end Long
end Universal
