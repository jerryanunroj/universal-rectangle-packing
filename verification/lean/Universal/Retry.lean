import Universal.Short
import Universal.LongBounds

/-! # What one failed test implies

The initial hypotheses are the standing row and an actual failed
flat test. In the conclusion for the short base either a repeat
test succeeds with selected pieces in the gap, or *all* the small
pieces fit there with the stated area bound. No hypothesis about the
impossibility of packing the input is needed. -/

noncomputable section
namespace Universal
variable {P T R U V A N : Tiles} {S F : Tile} {B D d : ℝ}

/-- A successful exact repeat test, retaining both S and the original
leader F. The rectangles in the gap are stored upright. -/
def RepeatTest (P : Tiles) (S : Tile) (T : Tiles) (F : Tile) (B D : ℝ) :=
  ∃ a r : Tiles, (a ++ F :: r).Perm (S :: T) ∧ Small (B-width P) S.h a ∧
    Fits a (B-width P) S.h ∧ S ∈ F :: r ∧ Desc Tile.w (F :: r) ∧
    ¬ Crash P B S.h (D-F.w) F.h (flat r) ∧ Pack (flat (F :: r)) (Free P B D S.h)

theorem RepeatTest.pack (ok : RepeatTest P S T F B D) (i : Start P S T)
    (base : Base B D) (hp : width P ≤ B) : Fits (P ++ S :: T) B D := by
  obtain ⟨a,r,perm,_,fit,_,_,_,shelves⟩ := ok
  apply Fits.congr (assemble hp (i.hbound base) S.hn (i.uh.le.trans base.bounds.2.2.1)
    fit shelves)
  rw [List.append_assoc,bag_append,bag_append,bag_flat,← bag_append,bag_perm perm,bag_append]

theorem Start.meet_target (i : Start P S T) (f : Leader S T F) (base : Base B D)
    (hz : S.h < D-F.w) (target : eta P S F B D - (S.h-F.h)*S.w ≤ d^2)
    (g : Gap (B-width P) S.h d) (perm : (U ++ V).Perm (S :: T))
    (sm : Small (B-width P) S.h U) (mode : Mode (B-width P) S.h d U)
    (paid : d^2 ≤ area U) : RepeatTest P S T F B D := by
  obtain ⟨a,b,p,ha,fit⟩ := g.choose sm mode paid
  have sp : Small (B-width P) S.h a := sm.sub fun _ h => p.mem_iff.mp (List.mem_append_left _ h)
  have eq := (p.append_right V).trans perm
  rw [List.append_assoc] at eq
  have stay : ∀ t ∈ S :: T, S.w ≤ t.w → t ∈ b ++ V := by
    intro t ht hs
    rcases List.mem_append.mp (eq.mem_iff.mpr ht) with h|h
    · exfalso
      linarith only [i.cross,(sp t h).2.2,base.bounds.2.1,hs]
    exact h
  obtain ⟨l,k,hk⟩ := List.mem_iff_append.mp (stay _ f.mem (f.top S (by simp)))
  obtain ⟨r,h,order⟩ := sorted Tile.w (l ++ k)
  have pf : (F :: r).Perm (b ++ V) := by rw [hk];exact (h.cons F).trans List.perm_middle.symm
  have all := (pf.append_left a).trans eq
  have keep := pf.mem_iff.mpr (stay S (by simp) le_rfl)
  have hr : ∀ p ∈ r, p ∈ S :: T :=
    fun p hmem => all.mem_iff.mp (List.mem_append_right _ (.tail _ hmem))
  have ho : Desc Tile.w (F :: r) :=
    List.pairwise_cons.mpr ⟨fun t hmem => f.top t (hr t hmem),order⟩
  have no : ¬ Crash P B S.h (D-F.w) F.h (flat r) := by
    intro fail
    linarith only [i.saving f hz all keep fail,ha,target,excess_nn P (D-F.w)]
  refine ⟨a,r,all,sp,fit,keep,ho,no,?_⟩
  have sorted : Desc Tile.h (flat (F :: r)) := List.pairwise_map.mpr ho
  exact (shelves P B D S.h F.turn (flat r) sorted
    (fun t ht => (i.tail _ (hr _ (mem_flat.mp ht))).2)).resolve_right no

theorem short_after_failure (i : Start P S T) (f : Leader S T F)
    (perm : (F :: R).Perm (S :: T)) (fail : Crash P H S.h (W-F.w) F.h (flat R)) :
    α < S.h ∧ S.h < W/2 ∧ δ < q P ∧ S.h-q P < Δ+e/α ∧ S.h-q P < 4*Δ/3 ∧
      (RepeatTest P S T F H W ∨ ∃ A N, (A ++ N).Perm T ∧ Short P S A N) := by
  have hz : S.h < W-F.w := by
    obtain ⟨_,_,h,g⟩ := i.lb f
    linarith only [h,g,i.half]
  have pos : 0 < eta P S F H W - (S.h-F.h)*S.w := by
    have t := i.saving (a := []) f hz perm (perm.mem_iff.mpr (by simp)) fail
    rw [area_nil] at t
    linarith only [t,excess_nn P (W-F.w)]
  obtain ⟨hu,_,ht⟩ := short_allowance i f pos
  let d := Real.sqrt (eta P S F H W - (S.h-F.h)*S.w)
  have he : d^2 = eta P S F H W - (S.h-F.h)*S.w := Real.sq_sqrt pos.le
  have dp : 0 < d := Real.sqrt_pos.mpr pos
  have hq : q P ≤ S.h - Δ := by rw [q_eq]; linarith only [i.gu]
  obtain ⟨hq',h₁,g,h₂⟩ := short_gap hu.le i.half.le dp hq (he.trans_le ht)
  have strong : S.h-q P < Δ+e/α := by
    have g : S.h-q P-Δ < e/α := by
      apply (lt_div_iff₀ apos).mpr
      linarith only [ht,he,pool_le S.h,sq_pos_of_pos dp]
    linarith only [g]
  refine ⟨hu,i.half,hq',strong,h₁,?_⟩
  obtain ⟨A,N,hA,hsm,hl⟩ := split (fun p => p.w ≤ q P) T
  have small : Small (q P) S.h A :=
    i.small (fun p h => .tail _ (hA.mem_iff.mp (List.mem_append_left _ h))) hsm
  have p' : (A ++ S :: N).Perm (S :: T) := List.perm_middle.trans (hA.cons S)
  rcases le_total (d^2) (area A) with ha|ha
  · exact .inl (i.meet_target f .short hz he.ge g p' small (.inr (.inr h₂)) ha)
  exact .inr ⟨A,N,hA,i.reorder hA,hu,hq',h₁,small,fun t hx => lt_of_not_ge (hl t hx),
    g.small_fit small ha,ha.trans (he.trans_le ht)⟩

theorem long_after_failure (i : Start P S T) (wide : H < width P) (f : Leader S T F)
    (perm : (F :: R).Perm (S :: T)) (fail : Crash P W S.h (Z F) F.h (flat R)) :
    ∃ d, Long P S T F R d := by
  have pos : 0 < eta P S F W H := by
    have g := shelf_bound (p := F.turn) (D := H) fail (i.tail _ f.mem).2
      (i.uh.trans HW) (fun p hmem => (i.row _ hmem).1)
    have ha := area_perm perm
    simp only [area_cons,area_flat,Tile.turn_w,Tile.turn_h,Tile.turn_area] at g ha
    unfold eta
    linarith only [i.budget,g,ha]
  have hz := positive_depth i wide f pos
  have hp : 0 < allowance P S F := by
    have h := i.saving (a := []) f hz perm (perm.mem_iff.mpr (by simp)) fail
    rw [area_nil] at h
    unfold allowance
    linarith only [h,excess_nn P (H-F.w),
      mul_le_mul_of_nonneg_left i.gs.le (sub_nonneg.mpr (i.tail _ f.mem).2)]
  exact ⟨Real.sqrt (allowance P S F),i,wide,f,perm,⟨R,.refl _,fail⟩,
    Real.sqrt_pos.mpr hp,Real.sq_sqrt hp.le⟩

end Universal
