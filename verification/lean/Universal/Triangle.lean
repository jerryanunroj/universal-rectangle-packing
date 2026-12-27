import Universal.Breaks

/-! # Turning at the midpoint of the final interval -/

noncomputable section
namespace Universal.Alg

structure Turn (P : Tiles) (L m : ℝ) where
  a : Tiles
  b : Tiles
  perm : (a ++ b).Perm P
  room : width a < L-m
  tall : ∀ p ∈ a, m < p.h
  low : ∀ p ∈ b, p.h ≤ L-width a
  triangle : ((L-m)^2 - (L-m-width a)^2)/2 ≤ excess a m
  work : ℕ
  bound : work ≤ 3000*P.length+10

variable {P : Tiles} {L m : ℝ}

def turn (P : Tiles) (L m : ℝ) (h : m < L) (budget : excess P m ≤ (L-m)^2/2) :
    Turn P L m := by
  have ini : integral P L (L-m) ≤ excess P L := by
    rw [integral,sub_sub_cancel]
    linarith only [budget,excess_nn P L]
  let init := initial P L (L-m) (by linarith) ini
  let z := init.val.search
  let v := (z.a + z.b)/2
  let s := parts P fun p => L-p.h < v
  have ha := z.gap
  have hb := z.right
  have av : z.a < v := by unfold v; linarith
  have vb : v < z.b := by unfold v; linarith
  have tall : ∀ p ∈ s.yes, L-z.a ≤ p.h := by
    intro p hp
    by_contra! small
    exact not_lt.mpr (z.clear p (s.yes_mem p hp) (by linarith)) ((s.good p hp).trans vb)
  have low : ∀ p ∈ s.no, p.h ≤ L-z.b := by
    intro p hp
    have ht := z.clear p (s.no_mem p hp) (by linarith only [av,s.bad p hp])
    linarith
  have eq (y : ℝ) (yl : z.a ≤ y) (yh : y ≤ z.b) :
      integral P L y = area s.yes - width s.yes * (L-y) - y^2/2 := by
    have bt := excess_zero (l := s.no) (z := L-y) (fun p hp => by linarith only [yh,low p hp])
    have at' := area_eq (l := s.yes) (z := L-y) (fun p hp => by linarith only [yl,tall p hp])
    rw [integral,← excess_perm s.perm,excess_append,bt]
    linarith only [at']
  have xr : width s.yes ≤ v := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ha)
    unfold v
    linarith only [eq z.a le_rfl ha.le,eq z.b ha.le le_rfl,z.signA,z.signB]
  have tm : ∀ p ∈ s.yes, m < p.h :=
    fun p hp => by linarith only [ha,hb,tall p hp]
  refine ⟨s.yes,s.no,s.perm,by linarith,tm,
    fun p hp => by linarith only [low p hp,xr,vb],?_,z.work+180*P.length+5,?_⟩
  · linarith only [eq z.a le_rfl ha.le,z.signA,excess_nn P L,
      area_eq (fun p hp => (tm p hp).le),sq_nonneg (z.a - width s.yes)]
  · have := init.property
    have := z.bound
    omega

end Universal.Alg
