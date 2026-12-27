import Universal.Strip

/-! # Selecting and fitting pieces in the bottom gap

The only comparisons required for selection are with the target and
half the target. Lists may contain repeated shapes. -/

noncomputable section
namespace Universal

variable {a l r : Tiles} {x y : Tile} {b u d L : ℝ}

def Selected (L : ℝ) (a : Tiles) : Prop :=
  (∃ p, a = [p]) ∨ (∃ x y : Tile, a = [x,y] ∧ x.area < L ∧ y.area < L) ∨
    area a ≤ 3*L/2

theorem select (hL : 0 < L) (hl : L ≤ area l) :
    ∃ a r : Tiles, (a ++ r).Perm l ∧ L ≤ area a ∧ Selected L a := by
  by_cases single : ∃ p ∈ l, L ≤ p.area
  · obtain ⟨p,hp,h⟩ := single
    obtain ⟨a,r,rfl⟩ := List.mem_iff_append.mp hp
    exact ⟨[p],a ++ r,(List.perm_middle (a := p) (l₁ := a) (l₂ := r)).symm,by simpa using h, .inl ⟨_,rfl⟩⟩
  push Not at single
  obtain ⟨large,small,perm,h₁,h₂⟩ := split (fun t => L/2 ≤ t.area) l
  rw [← area_perm perm,area_append] at hl
  by_cases big : L ≤ area large
  · have hd : ∀ p ∈ large, p.area < L :=
      fun p hp => single p (perm.mem_iff.mp (List.mem_append_left _ hp))
    match large with
    | [] => rw [area_nil] at big; linarith
    | [p] => simp at big; exact (not_lt.mpr big (hd p (by simp))).elim
    | p :: q :: rest =>
      have hx := h₁ p (by simp)
      have hy := h₁ q (by simp)
      exact ⟨[p,q],rest ++ small,perm,by simp; linarith only [hx,hy],
        .inr (.inl ⟨_,_,rfl,hd p (by simp),hd q (by simp)⟩)⟩
  rcases hl.eq_or_lt with hg|hg
  · refine ⟨large ++ small,[],by simpa,by rw [area_append,hg],.inr (.inr ?_)⟩
    rw [area_append]
    linarith
  obtain ⟨t,p,r,rfl,ht,hp⟩ := cross Tile.area small
    (by linarith : 0 ≤ L - area large) (by change L - area large < area small; linarith)
  have hs := lt_of_not_ge (h₂ p (by simp))
  change area t ≤ L - area large at ht
  change L - area large < area t + p.area at hp
  refine ⟨large ++ (t ++ [p]),r,by simpa using perm,?_,.inr (.inr ?_)⟩ <;>
    simp only [area_append,area_cons,area_nil] <;> linarith

/-- For d positive these are exactly √2 d ≤ b and b + d ≤ u. -/
structure Gap (b u d : ℝ) : Prop where
  pos : 0 < d
  base : 0 < b
  low : 2*d^2 ≤ b^2
  span : b+d ≤ u

def Small (b u : ℝ) (l : Tiles) : Prop :=
  ∀ p ∈ l, p.w ≤ p.h ∧ p.h ≤ u ∧ p.w ≤ b

def Mode (b u d : ℝ) (l : Tiles) : Prop :=
  (∀ p ∈ l, b < p.h) ∨ (∀ p ∈ l, p.h ≤ b) ∨ (3*d ≤ u ∧ 3*d ≤ 2*b)

theorem Small.sub (h : Small b u l) (ha : ∀ p ∈ a, p ∈ l) : Small b u a :=
  fun p hp => h p (ha p hp)

theorem Mode.sub (h : Mode b u d l) (ha : ∀ p ∈ a, p ∈ l) : Mode b u d a := by
  rcases h with h|h|h
  · exact .inl fun p hp => h _ (ha p hp)
  · exact .inr (.inl fun p hp => h _ (ha p hp))
  exact .inr (.inr h)

namespace Gap
variable (g : Gap b u d)
include g

theorem db : d < b := by nlinarith only [g.low,g.pos,g.base]
theorem bu : b < u := by linarith only [g.span,g.pos]
theorem up : 0 < u := g.base.trans g.bu
theorem rlow : b+d ≤ min u (2*b) := le_min g.span (by linarith only [g.db])

theorem strip_fit (h : Small b u l) (ht : 2*area l ≤ min u (2*b)*d) : Fits l b u := by
  let r := min u (2*b)
  have hr : 0 < r := lt_of_lt_of_le (add_pos g.base g.pos) g.rlow
  have hb : d + r/8 ≤ b := by
    have t : 4*d ≤ 3*b := by nlinarith only [g.low,g.base,g.pos]
    linarith only [t,show r ≤ 2*b from min_le_right _ _]
  apply Fits.swap
  apply strip_standing hr (min_le_left _ _) (fun p hp => ⟨(h p hp).1,(h p hp).2.1⟩)
  change 2*area l ≤ r*d at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hb hr.le]

theorem small_fit (h : Small b u l) (ht : area l ≤ d^2) : Fits l b u := by
  apply g.strip_fit h
  have t : 2*d ≤ min u (2*b) := by linarith only [g.rlow,g.db]
  linarith only [ht,mul_le_mul_of_nonneg_right t g.pos.le]

theorem half_fit (h : Small b u l) (ht : area l ≤ d^2)
    (hl : ∀ p ∈ l, b < p.h) : Fits l (b/2) u := by
  apply Fits.row _ (fun p hp => (h p hp).2.1)
  apply le_of_mul_le_mul_right _ g.base
  linarith only [floor_area (l := l) (fun p hp => (hl p hp).le), ht,g.low]

theorem long_fit (h : Small b u l) (ht : area l ≤ 2*d^2)
    (hl : ∀ p ∈ l, b < p.h) : Fits l b u := by
  apply Fits.row _ (fun p hp => (h p hp).2.1)
  apply le_of_mul_le_mul_right _ g.base
  linarith only [floor_area (l := l) (fun p hp => (hl p hp).le), ht,g.low]

theorem short_fit (h : Small b u l) (ht : area l ≤ 3*d^2/2)
    (hl : ∀ p ∈ l, p.h ≤ b) : Fits l b u := by
  have t : (7/5:ℝ)*d ≤ b := by nlinarith only [g.low,g.base,g.pos]
  apply strip_standing g.base le_rfl (fun p hp => ⟨(h p hp).1,hl p hp⟩)
  linarith only [mul_le_mul_of_nonneg_right g.span g.base.le, ht,g.low,sq_nonneg d,
    mul_le_mul_of_nonneg_right t g.pos.le]

theorem mixed (hx : x.w ≤ x.h ∧ x.h ≤ u ∧ x.w ≤ b)
    (hy : y.w ≤ y.h ∧ y.h ≤ u ∧ y.w ≤ b)
    (ax : x.area < d^2) (ay : y.area < d^2) (hyb : y.h ≤ b)
    (h₁ : 3*d ≤ u) (h₂ : 3*d ≤ 2*b) : Fits [x,y] b u := by
  unfold Tile.area at ax ay
  have hys : y.w < d := by nlinarith only [ay,g.pos,y.wp,mul_le_mul_of_nonneg_left hy.1 y.wn]
  rcases le_or_gt x.h (2*d) with hx'|hx'
  · have a := Fits.one (p := x) (w := x.w) (h := x.h) le_rfl le_rfl
    have t : Fits [x] b x.h := a.mono hx.2.2 le_rfl
    have s : Fits [y] b y.w := (Fits.one (p := y) le_rfl hyb).swap
    exact t.above s x.hn y.wn (by linarith only [h₁,hx',hys])
  have hxs : x.w < d/2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*d by linarith only [g.pos])
    linarith only [ax,mul_lt_mul_of_pos_left hx' x.wp]
  exact Fits.row (by simp; linarith only [hxs,hys,h₂]) (by simp [hx.2.1,hy.2.1])

theorem pair (h : Small b u [x,y]) (m : Mode b u d [x,y])
    (ax : x.area < d^2) (ay : y.area < d^2) : Fits [x,y] b u := by
  have hx := h x (by simp)
  have hy := h y (by simp)
  have hxs : x.w < d := by
    unfold Tile.area at ax
    nlinarith only [ax,g.pos,x.wp,mul_le_mul_of_nonneg_left hx.1 x.wn]
  have hys : y.w < d := by
    unfold Tile.area at ay
    nlinarith only [ay,g.pos,y.wp,mul_le_mul_of_nonneg_left hy.1 y.wn]
  have hl (a : b < x.h) (c : b < y.h) : Fits [x,y] b u := by
    apply g.long_fit h (by simp; linarith only [ax,ay]) (by simp [a,c])
  have hs (a : x.h ≤ b) (c : y.h ≤ b) : Fits [x,y] b u := by
    apply Fits.swap
    exact Fits.row (by simp; linarith only [g.span,g.db,hxs,hys]) (by simp [a,c])
  rcases m with m | m | ⟨m₁,m₂⟩
  · exact hl (m _ (by simp)) (m _ (by simp))
  · exact hs (m _ (by simp)) (m _ (by simp))
  rcases le_or_gt y.h b with b₁|b₁
  · exact g.mixed hx hy ax ay b₁ m₁ m₂
  rcases le_or_gt x.h b with b₂|b₂
  · exact (g.mixed hy hx ay ax b₂ m₁ m₂).perm (.swap _ _ _)
  exact hl b₂ b₁

theorem fit (h : Small b u l) (m : Mode b u d l) (pick : Selected (d^2) l) :
    Fits l b u := by
  rcases pick with ⟨p,rfl⟩ | ⟨x,y,rfl,hx,hy⟩ | ht
  · have hp := h p (by simp)
    exact Fits.one hp.2.2 hp.2.1
  · exact g.pair h m hx hy
  rcases m with m|m|⟨m₁,m₂⟩
  · exact g.long_fit h (by linarith only [ht,sq_nonneg d]) m
  · exact g.short_fit h ht m
  · apply g.strip_fit h
    linarith only [ht,mul_le_mul_of_nonneg_right (le_min m₁ m₂) g.pos.le]

theorem choose (h : Small b u l) (m : Mode b u d l) (ht : d^2 ≤ area l) :
    ∃ a r : Tiles, (a ++ r).Perm l ∧ d^2 ≤ area a ∧ Fits a b u := by
  obtain ⟨a,r,perm,ha,sel⟩ := select (sq_pos_of_pos g.pos) ht
  have hm : ∀ p ∈ a, p ∈ l := fun p hp => perm.mem_iff.mp (List.mem_append_left _ hp)
  exact ⟨a,r,perm,ha,g.fit (h.sub hm) (m.sub hm) sel⟩

end Gap
end Universal
