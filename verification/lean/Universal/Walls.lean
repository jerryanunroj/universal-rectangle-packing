import Universal.Chord

/-! # The two distances from the walls

For closed chords on the edge of the band we first move into the open
band, then use closedness. This also covers an entire horizontal side
of an upright square. -/

noncomputable section
open Set
namespace Universal

variable {x y z s u v D d : ℝ} {p q r : Pose}

private theorem between_linear (a b c : ℝ) (h₁ : x ≤ u) (h₂ : u ≤ z)
    (l : |a*(x-b)+c| < s) (h : |a*(z-b)+c| < s) : |a*(u-b)+c| < s := by
  rw [abs_lt] at l h ⊢
  rcases le_total 0 a with ha|ha
  · constructor <;> linarith only [l.1,h.2,mul_le_mul_of_nonneg_left h₁ ha,
      mul_le_mul_of_nonneg_left h₂ ha]
  · constructor <;> linarith only [l.2,h.1,mul_le_mul_of_nonpos_left h₁ ha,
      mul_le_mul_of_nonpos_left h₂ ha]

theorem Pose.between (h₁ : x ≤ u) (h₂ : u ≤ z)
    (l : (x,y) ∈ interior (p.body s s)) (h : (z,y) ∈ interior (p.body s s)) :
    (u,y) ∈ interior (p.body s s) := by
  rw [p.mem_interior] at l h ⊢
  exact ⟨between_linear _ _ _ h₁ h₂ l.1 h.1,between_linear _ _ _ h₁ h₂ l.2 h.2⟩

theorem DisjointAt.symm (h : DisjointAt p q s s s s) : DisjointAt q p s s s s :=
  Disjoint.symm h

theorem DisjointAt.miss (h : DisjointAt p q s s s s)
    (a : (x,y) ∈ interior (p.body s s)) (b : (x,y) ∈ interior (q.body s s)) : False :=
  disjoint_left.mp h a b

theorem centers_ne (hs : 0 < s) (hd : d < 2*s)
    (hp : FitsAt p D d s s) (hq : FitsAt q D d s s)
    (sep : DisjointAt p q s s s s) : p.x ≠ q.x := by
  have h₁ : d-s < d/2 := by linarith
  have h₂ : d/2 < s := by linarith
  intro h
  have a := p.band_center hs hp h₁ h₂
  rw [h] at a
  exact sep.miss a (q.band_center hs hq h₁ h₂)

theorem pair_width (hs : 0 < s) (hd : d < 2*s)
    (hp : FitsAt p D d s s) (hq : FitsAt q D d s s)
    (sep : DisjointAt p q s s s s) : 2*s ≤ D := by
  by_contra! small
  have h (r : Pose) (fit : FitsAt r D d s s) : (D/2,d/2) ∈ interior (r.body s s) := by
    apply r.band_open hs fit (by linarith) (by linarith)
    obtain ⟨l,b,_⟩ := r.extrema hs.le fit
    rw [abs_lt]
    unfold Pose.core
    constructor <;> linarith only [l,b,small]
  exact sep.miss (h p hp) (h q hq)

theorem wall_left (hs : 0 < s) (hp : FitsAt p D d s s) (hq : FitsAt q D d s s)
    (sep : DisjointAt p q s s s s) (order : p.x < q.x)
    (h₁ : d-s < y) (h₂ : y < s) (point : (x,y) ∈ interior (q.body s s)) :
    s ≤ x := by
  by_contra! h
  rcases le_or_gt x p.x with hx|hx
  · exact sep.miss (p.band_center hs hp h₁ h₂)
      (Pose.between hx order.le point (q.band_center hs hq h₁ h₂))
  have low := (p.extrema hs.le hp).1
  apply sep.miss _ point
  apply p.band_open hs hp h₁ h₂
  rw [abs_of_pos (sub_pos.mpr hx)]
  unfold Pose.core
  linarith only [low,h]

theorem wall_right (hs : 0 < s) (hq : FitsAt q D d s s) (hr : FitsAt r D d s s)
    (sep : DisjointAt q r s s s s) (order : q.x < r.x)
    (h₁ : d-s < y) (h₂ : y < s) (point : (x,y) ∈ interior (q.body s s)) :
    x ≤ D-s := by
  by_contra! h
  rcases le_or_gt r.x x with hx|hx
  · exact sep.miss (Pose.between order.le hx (q.band_center hs hq h₁ h₂) point)
      (r.band_center hs hr h₁ h₂)
  have high := (r.extrema hs.le hr).2.1
  apply sep.miss point
  apply r.band_open hs hr h₁ h₂
  rw [abs_of_neg (sub_neg.mpr hx)]
  unfold Pose.core
  linarith only [high,h]

private theorem interpolate {a b t : ℝ} (h : |a| < s) (g : |b| ≤ s)
    (ht : t ∈ Ico (0:ℝ) 1) : |(1-t)*a + t*b| < s := by
  rw [abs_lt] at h ⊢
  rw [abs_le] at g
  have h₁ := sub_pos.mpr ht.2
  constructor
  · linarith only [mul_lt_mul_of_pos_left h.1 h₁,mul_le_mul_of_nonneg_left g.1 ht.1]
  · linarith only [mul_lt_mul_of_pos_left h.2 h₁,mul_le_mul_of_nonneg_left g.2 ht.1]

theorem Pose.approach (h : (u,v) ∈ interior (p.body s s)) (g : (x,y) ∈ p.body s s)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ((1-t)*u+t*x,(1-t)*v+t*y) ∈ interior (p.body s s) := by
  rw [p.mem_interior] at h ⊢
  rw [p.mem_body] at g
  constructor
  · have a := interpolate h.1 g.1 ht
    convert a using 2
    simp only [localX]
    ring
  · have a := interpolate h.2 g.2 ht
    convert a using 2
    simp only [localY]
    ring

theorem middle_wall (hs : 0 < s) (hd : d < 2*s)
    (hp : FitsAt p D d s s) (hq : FitsAt q D d s s) (hr : FitsAt r D d s s)
    (h₁ : DisjointAt p q s s s s) (h₂ : DisjointAt q r s s s s)
    (o₁ : p.x < q.x) (o₂ : q.x < r.x)
    (lo : d-s ≤ y) (hi : y ≤ s) (h : (x,y) ∈ q.body s s) : x ∈ Icc s (D-s) := by
  let f (t : ℝ) := (1-t)*q.x+t*x
  have cf : Continuous f := by unfold f; fun_prop
  have inc : Ico (0:ℝ) 1 ⊆ f ⁻¹' Icc s (D-s) := by
    intro t ht
    have sm : d-s < d/2 := by linarith only [hd]
    have lg : d/2 < s := by linarith only [hd]
    have hm := Pose.approach (q.band_center hs hq sm lg) h ht
    have a : d-s < (1-t)*(d/2)+t*y := by
      linarith only [mul_lt_mul_of_pos_left sm (sub_pos.mpr ht.2),
        mul_le_mul_of_nonneg_left lo ht.1]
    have b : (1-t)*(d/2)+t*y < s := by
      linarith only [mul_lt_mul_of_pos_left lg (sub_pos.mpr ht.2),
        mul_le_mul_of_nonneg_left hi ht.1]
    exact ⟨wall_left hs hp hq h₁ o₁ a b hm,wall_right hs hq hr h₂ o₂ a b hm⟩
  have hlim := closure_minimal inc (isClosed_Icc.preimage cf)
  rw [closure_Ico zero_ne_one] at hlim
  have out : f 1 ∈ Icc s (D-s) := hlim (right_mem_Icc.mpr zero_le_one)
  simpa only [f,sub_self,zero_mul,zero_add,one_mul] using out

theorem ordered_three (hs : 0 < s) (hd : d < 2*s)
    (hp : FitsAt p D d s s) (hq : FitsAt q D d s s) (hr : FitsAt r D d s s)
    (h₁ : DisjointAt p q s s s s) (h₂ : DisjointAt q r s s s s)
    (o₁ : p.x < q.x) (o₂ : q.x < r.x) :
    min (3*s) ((4+2*W)*s-2*d) ≤ D := by
  obtain ⟨x,y,lo,hi,h⟩ := q.common_chord hs hd hq
  have ht := (half_pos (chord_pos hs hd)).le
  have a := middle_wall hs hd hp hq hr h₁ h₂ o₁ o₂ lo hi
    (h (x-chord s d/2) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg ht]))
  have b := middle_wall hs hd hp hq hr h₁ h₂ o₁ o₂ lo hi
    (h (x+chord s d/2) (by rw [add_sub_cancel_left,abs_of_nonneg ht]))
  have n : 2*s + chord s d ≤ D := by linarith only [a.1,b.2]
  unfold chord at n
  rw [add_min] at n
  convert n using 2 <;> ring_nf

end Universal
