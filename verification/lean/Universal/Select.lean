import Universal.Fill

/-! # Gap selection by two comparisons with the area target -/

noncomputable section
namespace Universal.Alg

variable {b u d L : ℝ} {l a r : Tiles}

structure Pick (l : Tiles) (L : ℝ) where
  a : Tiles
  r : Tiles
  perm : (a ++ r).Perm l
  enough : L ≤ area a
  price : Selected L a

def pickTwo (L : ℝ) (a r : Tiles) (hL : 0 < L) (h : L ≤ area a)
    (lo : ∀ p ∈ a, L/2 ≤ p.area) (hi : ∀ p ∈ a, p.area < L)
    (perm : (a ++ r).Perm l) : Pick l L := by
  match a with
  | [] =>
    rw [area_nil] at h
    exact False.elim (by linarith)
  | [p] =>
    have := hi p (by simp)
    rw [area_cons,area_nil] at h
    linarith
  | p :: q :: t =>
    refine ⟨[p,q],t ++ r,perm,?_,.inr (.inl ⟨p,q,rfl,hi p (by simp),hi q (by simp)⟩)⟩
    simp only [area_cons,area_nil]
    linarith only [lo p (by simp),lo q (by simp)]

def pick (l : Tiles) (L : ℝ) (hL : 0 < L) (hl : L ≤ area l) : Pick l L := by
  let s := parts l fun p => L ≤ p.area
  match hs : s.yes with
  | p :: t =>
    have h := s.perm
    have k := s.good
    rw [hs] at h k
    exact ⟨[p],t ++ s.no,h,by simpa using k p (by simp),.inl ⟨p,rfl⟩⟩
  | [] =>
    have perm : s.no.Perm l := by
      have h := s.perm
      rw [hs,List.nil_append] at h
      exact h
    let m := parts s.no fun p => L/2 ≤ p.area
    have pm := m.perm.trans perm
    if e : L ≤ area m.yes then
      exact pickTwo L m.yes m.no hL e m.good
        (fun p hp => lt_of_not_ge (s.bad p (m.yes_mem _ hp))) pm
    else
      let x := fillTo m.no (L-area m.yes) (by linarith)
      have hg := area_perm pm
      rw [area_append] at hg
      have h := x.enough (by linarith)
      have pay := x.price (L/2) (by linarith) (fun p hp => (lt_of_not_ge (m.bad _ hp)).le)
      refine ⟨m.yes ++ x.used,x.rest,?_,?_,.inr (.inr ?_)⟩
      · rw [List.append_assoc]
        exact ((List.Perm.of_eq x.eq.symm).append_left _).trans pm
      · rw [area_append];linarith only [h]
      · rw [area_append];linarith only [pay]

variable {x y : Tile}

def bothLong (g : Gap b u d) (h : Small b u l)
    (ht : area l ≤ 2*d^2) (hl : ∀ p ∈ l, b < p.h) : Plan l b u := by
  apply Plan.row _ (fun p hp => (h p hp).2.1)
  apply le_of_mul_le_mul_right _ g.base
  linarith only [floor_area (l := l) (fun p hp => (hl p hp).le),ht,g.low]

def halfGap (g : Gap b u d) (h : Small b u l)
    (ht : area l ≤ d^2) (hl : ∀ p ∈ l, b < p.h) : Plan l (b/2) u := by
  apply Plan.row _ (fun p hp => (h p hp).2.1)
  apply le_of_mul_le_mul_right _ g.base
  linarith only [floor_area (l := l) (fun p hp => (hl p hp).le),ht,g.low]

/-- The decision uses the actual sum of the heights. The square root
appearing in the hypotheses is never evaluated. -/
def mixed (g : Gap b u d)
    (hx : x.w ≤ x.h ∧ x.h ≤ u ∧ x.w ≤ b)
    (hy : y.w ≤ y.h ∧ y.h ≤ u ∧ y.w ≤ b)
    (ax : x.area < d^2) (ay : y.area < d^2) (hyb : y.h ≤ b)
    (h₁ : 3*d ≤ u) (h₂ : 3*d ≤ 2*b) : Plan [x,y] b u := by
  unfold Tile.area at ax ay
  have hys : y.w < d := by nlinarith only [ay,g.pos,y.wp,mul_le_mul_of_nonneg_left hy.1 y.wn]
  if f : x.h + y.w ≤ u then
    exact (Plan.one (p := x) hx.2.2 le_rfl).above
      (Plan.one (p := y) le_rfl hyb).swap x.hn y.wn f
  else
    have hx' : 2*d < x.h := by linarith only [h₁,hys,f]
    have hxs : x.w < d/2 := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*d by linarith only [g.pos])
      linarith only [ax,mul_lt_mul_of_pos_left hx' x.wp]
    exact Plan.row (by simp;linarith only [hxs,hys,h₂]) (by simp [hx.2.1,hy.2.1])

def pair (g : Gap b u d) (h : Small b u [x,y]) (m : Mode b u d [x,y])
    (ax : x.area < d^2) (ay : y.area < d^2) : Plan [x,y] b u := by
  have hx := h x (by simp)
  have hy := h y (by simp)
  have hxs : x.w < d := by
    unfold Tile.area at ax
    nlinarith only [ax,g.pos,x.wp,mul_le_mul_of_nonneg_left hx.1 x.wn]
  have hys : y.w < d := by
    unfold Tile.area at ay
    nlinarith only [ay,g.pos,y.wp,mul_le_mul_of_nonneg_left hy.1 y.wn]
  if a : x.h ≤ b then
    if c : y.h ≤ b then
      exact (Plan.row (by simp;linarith only [g.span,g.db,hxs,hys]) (by simp [a,c])).swap
    else
      have mo : 3*d ≤ u ∧ 3*d ≤ 2*b := by
        rcases m with m|m|m
        · exact (not_le.mpr (m x (by simp)) a).elim
        · exact (c (m y (by simp))).elim
        exact m
      exact (mixed g hy hx ay ax a mo.1 mo.2).perm (.swap _ _ _)
  else if c : y.h ≤ b then
    have mo : 3*d ≤ u ∧ 3*d ≤ 2*b := by
      rcases m with m|m|m
      · exact (not_le.mpr (m y (by simp)) c).elim
      · exact (a (m x (by simp))).elim
      exact m
    exact mixed g hx hy ax ay c mo.1 mo.2
  else
    exact bothLong g h (by simp;linarith only [ax,ay]) (by simp [lt_of_not_ge a,lt_of_not_ge c])

end Universal.Alg
