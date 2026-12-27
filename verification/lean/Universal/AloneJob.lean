import Universal.Construct

/-! # The short base with no remaining large pieces -/

noncomputable section
namespace Universal.Alg

variable {P A : Tiles} {S : Tile} {M : Model} {n : ℕ}

def aloneTurn (g : Grid M n) (i : Short P S A [])
    (len : P.length + A.length ≤ n) (crowded : H-S.h < block P (W-S.w)) :
    Job M n 5 (Answer P S (A ++ [])) := by
  let v := slice P (W-S.w)
  let a := v.a
  let b := v.b
  have perm : (a ++ b).Perm P := v.perm
  have h₁ : ∀ t ∈ a, W-S.w < t.h := v.tall
  have h₂ : width a = block P (W-S.w) := v.width_eq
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
  let t := turn b L S.w hs cap
  let k := t.a
  let r := t.b
  have pk : (k ++ r).Perm b := t.perm
  have cut : width k < L-S.w := t.room
  have fit : ∀ p ∈ r, p.h ≤ L-width k := t.low
  have he := width_perm pk
  rw [width_append] at he
  have ur : S.h ≤ L-width k := by
    have hne : r ≠ [] := by
      intro h
      rw [h,width_nil] at he
      linarith only [cut,he,hw]
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil r hne
    exact (hr p (pk.mem_iff.mp (List.mem_append_right _ hp))).1.trans (fit p hp)
  have hl : Plan (a ++ k) (width a + width k) H := by
    apply Plan.row (by rw [width_append])
    simp only [List.forall_mem_append]
    exact ⟨fun p hp => i.hbound .long _ (perm.mem_iff.mp (List.mem_append_left _ hp)),
      fun p hp => (hr p (pk.mem_iff.mp (List.mem_append_left _ hp))).2.trans Hgt.le⟩
  have stack := turned fit (le_refl (width r))
  have bot := stack.above (Plan.one (p := S) (i.su.trans ur) le_rfl) (width_nn r) S.hn
    (le_refl (width r + S.h))
  have hs' : 2*(area A+ε) + S.h^2/8 ≤ (H-(width r+S.h))*S.h := by
    have h := i.strip_margin
    unfold q at h
    unfold ε
    linarith only [h,mul_lt_mul_of_pos_right crowded S.hp,congrArg (· * S.h) hg,
      congrArg (· * S.h) he,mul_nonneg (width_nn k) S.hn]
  have price : area A ≤ 1 := by
    have u := i.budget
    rw [List.append_nil] at u
    linarith only [u,area_nn P,S.ap]
  let res := roundStrip g A S.h (H-(width r+S.h)) S.hp i.side (by omega) price
    (fun t ht => ⟨(i.small t ht).1,(i.small t ht).2.1⟩) hs'
  let top := res.val.mono ur le_rfl
  have sizes := perm.length_eq
  rw [List.length_append] at sizes
  refine ⟨?_,(res.bill.plus (t.bill (by omega))).plus (.scans M n 60)⟩
  have hn : 0 ≤ H-(width r+S.h) := nonneg_of_mul_nonneg_left
    (by linarith only [hs',area_nn A,sq_nonneg S.h,eps_pos]) S.hp
  have right := bot.above top (add_nonneg (width_nn r) S.hn) hn
    (by linarith : width r+S.h + (H-(width r+S.h)) ≤ H)
  apply Plan.congr (hl.side right (add_nonneg (width_nn a) (width_nn k)) (S.hn.trans ur)
    (by unfold L; linarith : width a+width k+(L-width k) ≤ W))
  rw [bag_append (l := P),← bag_perm perm,bag_append (l := a) (k := b),← bag_perm pk]
  simp [add_assoc,add_comm,add_left_comm]


def alone (g : Grid M n) (i : Short P S A []) (len : P.length + A.length ≤ n)
    (gap : Plan A (q P) S.h) : Job M n 7 (Answer P S (A ++ [])) := by
  let v := singleTest M i.toStart .short i.pshort.le (n := n) (by omega)
    A [S.turn] (by simp [Few,limit]) gap S.w (by linarith only [i.half,i.su])
    (by simp) (by simp [add_comm])
  cases v.val with
  | yes h => exact ⟨h,v.bill.up⟩
  | no h =>
    let t := aloneTurn g i len (by simpa using h)
    exact ⟨t.val,v.bill.plus t.bill⟩

end Universal.Alg
