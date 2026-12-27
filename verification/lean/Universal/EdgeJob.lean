import Universal.Construct

/-! # Coordinates for the one- and two-piece endings -/

noncomputable section
namespace Universal.Alg

variable {P A N : Tiles} {S t k : Tile} {M : Model} {n : ℕ}

def edgePlan (i : Short P S A N) (gap : Plan A (q P) S.h)
    (hn : N ≠ []) (ht : Plan N (W-1) (H-S.w)) : Answer P S (A ++ N) := by
  have full : Canvas P (fun z => LeftEdge S z ∧ q P ≤ z.y) := by
    apply (tierBands [W-S.h] P (fun p hp => (i.row p hp).2)).push (fun z => z.swap.invert H) (fun z => z.toTile.turn_shape)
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
      refine ⟨⟨⟨hy.ge,by linarith only [hw,i.pshort],by linarith only [hy,hz],
        by linarith only [hx]⟩,?_⟩,by unfold q; linarith only [hw]⟩
      by_cases h : W-S.h < z.h
      · exact .inr (by linarith only [i.reach hn,hb _ (by simp) h,i.su])
      · exact .inl (by linarith only [h,hy])
  have left : Canvas (P ++ A) (LeftEdge S) := by
    apply full.join gap.swap
    · exact fun _ _ a b => .inr (.inr (.inr (by linarith only [a.2,b.2.2.2])))
    · exact fun _ h => h.1
    · intro z h
      exact ⟨⟨h.1,h.2.1,by linarith only [h.2.2.1,i.side],
          by linarith only [h.2.2.2,i.qs,i.su,i.uh]⟩,
        .inl (by linarith only [h.2.2.1,i.half])⟩
  have right := ((Plan.one (p := S) le_rfl le_rfl).swap.atPos (W-S.h) 0).union
    (ht.atPos 1 S.w) (fun _ _ h g => .inr (.inr (.inl (by linarith only [h.2.2.2,g.2.1]))))
  apply Plan.congr (l := (P ++ A) ++ ([S] ++ N)) _ (by simp [add_comm,add_assoc])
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


def one (M : Model) (n : ℕ) (i : Tests P S A t []) (gap : Plan A (q P) S.h)
    (count : P.length ≤ n) : Job M n 2 (Answer P S (A ++ [t])) := by
  if h : t.w ≤ W-1 then
    exact ⟨edgePlan i.toShort gap (by simp) (Plan.one h i.one_height),(Bill.scans M n 400).up⟩
  else
    have hu := i.one_floor (lt_of_not_ge h)
    let sm := gap.mono (by unfold q;linarith only [HW] : q P ≤ W-width P) le_rfl
    let v := singleTest M i.toStart .long i.pw count A [S,t] (by simp [Few,limit]) sm S.h
      (by linarith only [hu]) (by simp [i.vu]) (by simp)
    refine ⟨?_,v.bill⟩
    cases v.val with
    | yes f => exact f
    | no h' => exact (not_lt.mpr (i.one_room (lt_of_not_ge h)) h').elim

def two (M : Model) (n : ℕ) (i : Tests P S A t [k]) (gap : Plan A (q P) S.h)
    (count : P.length ≤ n) : Job M n 2 (Answer P S (A ++ [t,k])) := by
  let B := max S.w (t.w+k.w)
  have ub : S.w ≤ B := le_max_left _ _
  have bk : t.w+k.w ≤ B := le_max_right _ _
  obtain ⟨hL,hg⟩ := i.enough
  let t' := turn P (W-B) (S.h+depth S.h t.w) hL hg
  let a := t'.a
  let r := t'.b
  have perm : (a ++ r).Perm P := t'.perm
  have cut : width a < W-B-(S.h+depth S.h t.w) := t'.room
  have fit : ∀ p ∈ r, p.h ≤ W-B-width a := t'.low
  have ha : Plan a (width a) H :=
    Plan.row le_rfl (fun p hp => i.hbound .long p (perm.mem_iff.mp (List.mem_append_left _ hp)))
  have hw := width_perm perm
  rw [width_append] at hw
  have h₂ : S.h ≤ W-B-width a := by linarith only [cut,i.depth_range.1]
  have middle : Plan (r ++ A) (W-B-width a) H :=
    (turned fit le_rfl).above (gap.swap.mono h₂ le_rfl) (width_nn r) i.qp.le
      (by unfold q; linarith only [hw,width_nn a])
  have left := ha.side middle (width_nn _) (S.hn.trans h₂)
    (by linarith : width a + (W-B-width a) ≤ W-B)
  have pair : Plan [t,k] B (H-S.h) :=
    Plan.row (by simpa using bk) (by simp [i.lengths.1.le,i.lengths.2.le])
  have right : Plan ([S] ++ [t,k]) B H :=
    (Plan.one (p := S) ub le_rfl).above pair S.hn (sub_nonneg.mpr i.uh.le) (by linarith)
  have ok := left.side right ((width_nn a).trans (by linarith only [h₂,S.hp] : width a ≤ W-B))
    (S.wn.trans ub) (by linarith : W-B+B ≤ W)
  refine ⟨ok.congr ?_,(t'.bill count).plus (.scans M n 60)⟩
  rw [bag_append (l := P),← bag_perm perm]
  simp [add_assoc,add_left_comm]

end Universal.Alg
