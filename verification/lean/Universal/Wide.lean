import Universal.Two
import Universal.Alone

/-! # One construction for two large pieces -/

noncomputable section
namespace Universal
variable {P A N : Tiles} {S t k : Tile}
namespace Tests
variable (i : Tests P S A t [k])
include i

theorem enough :
    S.h + depth S.h t.w < W-max S.w (t.w+k.w) ∧
    excess P (S.h+depth S.h t.w) ≤ (W-max S.w (t.w+k.w)-(S.h+depth S.h t.w))^2/2 := by
  have cap := i.raised
  refine ⟨?_,cap.le⟩
  by_contra! bad
  have h : W-max S.w (t.w+k.w)-(S.h+depth S.h t.w) = 0 := by linarith only [bad,i.two_widths.1]
  rw [h] at cap
  linarith only [cap,excess_nn P (S.h+depth S.h t.w)]

theorem placement : Fits (P ++ S :: (A ++ [t,k])) W H := by
  let B := max S.w (t.w+k.w)
  have ub : S.w ≤ B := le_max_left _ _
  have bk : t.w+k.w ≤ B := le_max_right _ _
  obtain ⟨hL,hg⟩ := i.enough
  obtain ⟨a,r,perm,cut,_,fit,_⟩ := turn_cut hL hg
  have ha : Fits a (width a) H :=
    Fits.row le_rfl (fun p hp => i.hbound .long p (perm.mem_iff.mp (List.mem_append_left _ hp)))
  have hw := width_perm perm
  rw [width_append] at hw
  have h₂ : S.h ≤ W-B-width a := by unfold B; linarith only [cut,i.depth_range.1]
  have middle : Fits (r ++ A) (W-B-width a) H :=
    (turned_stack fit le_rfl).above (i.fit.swap.mono h₂ le_rfl) (width_nn r) i.qp.le
      (by unfold q; linarith only [hw,width_nn a])
  have left := ha.side middle (width_nn _) (S.hn.trans h₂)
    (by linarith : width a + (W-B-width a) ≤ W-B)
  have pair : Fits [t,k] B (H-S.h) :=
    Fits.row (by simpa using bk) (by simp [i.lengths.1.le,i.lengths.2.le])
  have right : Fits ([S] ++ [t,k]) B H :=
    (Fits.one (p := S) ub le_rfl).above pair S.hn (sub_nonneg.mpr i.uh.le) (by linarith)
  have ok := left.side right ((width_nn a).trans (by linarith only [h₂,S.hp] : width a ≤ W-B))
    (S.wn.trans ub) (by linarith : W-B+B ≤ W)
  apply ok.congr
  rw [bag_append (l := P),← bag_perm perm]
  simp [add_assoc,add_left_comm]

end Tests

theorem Short.impossible (i : Short P S A N) (bad : Bad P S (A ++ N)) : False := by
  by_cases h : N = []
  · subst N; exact i.alone bad
  obtain ⟨t,r,j,b⟩ := choose_least i h bad
  match r with
  | [] => exact j.one b
  | [k] => exact b.no j.placement
  | _ :: _ :: _ => exact j.at_most_two

/-- Completion of the proof on the shorter base. -/
theorem Bad.long_only (i : Bad P S N) : H < width P := by
  by_contra! h
  obtain ⟨_,_,j,b⟩ := i.short h
  exact j.impossible b

end Universal
