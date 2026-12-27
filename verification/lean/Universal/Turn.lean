import Universal.Row

/-! # The triangle covered by a standing prefix -/

noncomputable section
namespace Universal

variable {a l r : Tiles} {u L m D : ℝ}

/-- Every member of the prefix exceeded the remaining horizontal
clearance when it was encountered. -/
def Kept : ℝ → Tiles → Prop
  | _, [] => True
  | L, p :: l => L < p.h ∧ Kept (L-p.w) l

theorem turning (L : ℝ) (order : Desc Tile.h l) :
    ∃ a r : Tiles, l = a ++ r ∧ Kept L a ∧ ∀ p ∈ r, p.h ≤ L - width a := by
  induction l generalizing L with
  | nil => exact ⟨[],[],rfl,trivial,by simp⟩
  | cons p l ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp order
    rcases le_or_gt p.h L with hn|hn
    · refine ⟨[],p :: l,rfl,trivial,?_⟩
      simp only [List.forall_mem_cons,width_nil,sub_zero]
      exact ⟨hn,fun t ht => (h _ ht).trans hn⟩
    obtain ⟨a,r,rfl,hk,hr⟩ := ih (L-p.w) hs
    exact ⟨p :: a,r,rfl,⟨hn,hk⟩,fun t ht => by
      rw [width_cons,← sub_sub]; exact hr t ht⟩

theorem Kept.tall (k : Kept L a) (hx : width a < L-m) : ∀ p ∈ a, m < p.h := by
  induction a generalizing L with
  | nil => simp
  | cons p a ih =>
    rw [Kept] at k
    rw [width_cons] at hx
    exact List.forall_mem_cons.mpr
      ⟨by linarith only [hx,p.wp,width_nn a,k.1], ih k.2 (by linarith)⟩

/-- If the standing width has reached the end of the triangle its
excess is strictly greater than the area of the whole triangle. -/
theorem Kept.reach (k : Kept L a) (hm : m < L) (hx : L-m ≤ width a) :
    (L-m)^2/2 < excess a m := by
  induction a generalizing L with
  | nil => rw [width_nil] at hx; linarith
  | cons p a ih =>
    rw [Kept] at k
    rw [width_cons] at hx
    rw [excess_cons,max_eq_left (sub_nonneg.mpr (hm.trans k.1).le)]
    have hp := mul_lt_mul_of_pos_left (sub_lt_sub_right k.1 m) p.wp
    rcases le_or_gt (L-m) p.w with h|h
    · linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hm.le),sq_nonneg (L-m),
        excess_nn a m,hp]
    · linarith only [ih k.2 (by linarith : m < L-p.w) (by linarith),hp,sq_nonneg p.w]

theorem Kept.triangle (k : Kept L a) (hx : width a < L-m) :
    ((L-m)^2 - (L-m-width a)^2)/2 ≤ excess a m := by
  induction a generalizing L with
  | nil => simp
  | cons p a ih =>
    have hm := k.tall hx p (by simp)
    rw [Kept] at k
    rw [width_cons] at hx ⊢
    rw [excess_cons,max_eq_left (sub_nonneg.mpr hm.le)]
    have hp := mul_lt_mul_of_pos_left (sub_lt_sub_right k.1 m) p.wp
    linarith only [ih k.2 (by linarith : width a < L - p.w - m),hp,sq_nonneg p.w]

theorem turn_cut (hm : m < L) (h : excess l m ≤ (L-m)^2/2) :
    ∃ a r : Tiles, (a ++ r).Perm l ∧ width a < L-m ∧
      (∀ p ∈ a, m < p.h) ∧ (∀ p ∈ r, p.h ≤ L-width a) ∧
      ((L-m)^2 - (L-m-width a)^2)/2 ≤ excess a m := by
  obtain ⟨s,perm,order⟩ := sorted Tile.h l
  obtain ⟨a,r,rfl,k,hr⟩ := turning L order
  rw [← excess_perm perm, excess_append] at h
  have hx : width a < L-m := by
    by_contra! bad
    linarith only [k.reach hm bad,excess_nn r m,h]
  exact ⟨a,r,perm,hx,k.tall hx,hr,k.triangle hx⟩

theorem turned_stack (hr : ∀ p ∈ r, p.h ≤ L) (hd : width r ≤ D) :
    Fits r L D := by
  have f := Fits.row hd hr
  exact f.swap

theorem turn_fit (hm : m < L) (hm0 : 0 ≤ m) (h : excess l m ≤ (L-m)^2/2)
    (hh : ∀ p ∈ l, p.h ≤ D) (hw : width l ≤ D) : Fits l L D := by
  obtain ⟨a,r,perm,hx,_,hr,_⟩ := turn_cut hm h
  have ha : Fits a (width a) D :=
    Fits.row le_rfl (fun p hp => hh p (perm.mem_iff.mp (List.mem_append_left _ hp)))
  rw [← width_perm perm, width_append] at hw
  have hb := turned_stack hr (by linarith only [hw,width_nn a] : width r ≤ D)
  exact (ha.side hb (width_nn _) (by linarith) (by linarith : width a + (L-width a) ≤ L)).perm perm

end Universal
