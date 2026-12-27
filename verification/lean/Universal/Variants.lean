import Universal.Main

/-! # Total area exactly one, squares, and the side bound -/

noncomputable section
namespace Universal

variable {D d : ℝ}

def UnitArea {I : Type} (w h : I → ℝ) :=
  (∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1) ∧ HasSum (fun i => w i*h i) 1

theorem pad {I : Type} {w h : I → ℝ} {s : ℝ}
    (sizes : ∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1)
    (total : HasSum (fun i => w i*h i) s) (low : s < 1) :
    ∃ a b : I ⊕ Unit → ℝ,
      UnitArea a b ∧ (∀ i, a (.inl i) = w i ∧ b (.inl i) = h i) ∧
      a (.inr ()) = b (.inr ()) := by
  let c := Real.sqrt (1-s)
  have hn := total.nonneg fun i => mul_nonneg (sizes i).1.le (sizes i).2.2.1.le
  have hc : 0 < c := Real.sqrt_pos.mpr (sub_pos.mpr low)
  have he : c^2 = 1-s := Real.sq_sqrt (sub_nonneg.mpr low.le)
  have hu : c ≤ 1 := by nlinarith only [hn,he,hc]
  let a := Sum.elim w (fun _ : Unit => c)
  let b := Sum.elim h (fun _ : Unit => c)
  refine ⟨a,b,⟨?_,?_⟩,fun _ => ⟨rfl,rfl⟩,rfl⟩
  · rintro (i|_)
    · exact sizes i
    exact ⟨hc,hu,hc,hu⟩
  · have g : HasSum (fun _ : Unit => c*c) (c*c) := by
      simp
    have h := HasSum.sum (f := fun i => a i * b i) total g
    rwa [show s+c*c = 1 by linarith only [he]] at h

theorem exact_iff : IsUniversal D d ↔
    ∀ {I : Type} [Countable I] {w h : I → ℝ}, UnitArea w h → Rotatable D d w h := by
  constructor
  · exact fun hu _ _ _ _ a => hu.pack ⟨a.1,1,le_rfl,a.2⟩
  intro g
  constructor
  intro I _ w h a
  obtain ⟨s,hl,ha⟩ := a.total
  rcases hl.eq_or_lt with rfl|hl
  · exact g ⟨a.sides,ha⟩
  obtain ⟨x,y,hx,hy,_⟩ := pad a.sides ha hl
  obtain ⟨p,hp,hs⟩ := g hx
  refine ⟨fun i => p (.inl i),fun i => ?_,fun i j h => ?_⟩
  · simpa only [(hy i).1,(hy i).2] using hp (.inl i)
  simpa only [(hy i).1,(hy i).2,(hy j).1,(hy j).2] using
    hs (.inl i) (.inl j) (fun he => h (Sum.inl.inj he))

theorem exact_orthogonal_iff : IsOrthogonalUniversal D d ↔
    ∀ {I : Type} [Countable I] {w h : I → ℝ}, UnitArea w h → Orthogonal D d w h := by
  constructor
  · exact fun hu _ _ _ _ a => hu.pack ⟨a.1,1,le_rfl,a.2⟩
  intro g
  constructor
  intro I _ w h a
  obtain ⟨s,hl,ha⟩ := a.total
  rcases hl.eq_or_lt with rfl|hl
  · exact g ⟨a.sides,ha⟩
  obtain ⟨x,y,hx,hy,_⟩ := pad a.sides ha hl
  obtain ⟨p,hp,hs⟩ := g hx
  refine ⟨fun i => p (.inl i),fun i => ?_,fun i j h => ?_⟩
  · simpa only [(hy i).1,(hy i).2] using hp (.inl i)
  exact hs (.inl i) (.inl j) (fun he => h (Sum.inl.inj he))

structure SquareUniversal (D d : ℝ) : Prop where
  pack : ∀ {I : Type} [Countable I] {s : I → ℝ}, Admissible s s → Rotatable D d s s

theorem SquareUniversal.minimum (h : SquareUniversal D d) :
    C ≤ D*d ∧ (D*d = C → (D = W ∧ d = H) ∨ (D = H ∧ d = W)) := by
  have t : ThreeTests D d := ⟨h.pack (test_exact (by decide : 0 < 1)).1,
    h.pack (test_exact (by decide : 0 < 2)).1,h.pack (test_exact (by decide : 0 < 3)).1⟩
  rcases le_total d D with a|a
  · have b := ordered_minimum a t
    exact ⟨b.1,fun e => .inl (b.2 e)⟩
  have b := ordered_minimum a (show ThreeTests d D from
    ⟨Rotatable.swap t.1,Rotatable.swap t.2.1,Rotatable.swap t.2.2⟩)
  rw [mul_comm d D] at b
  exact ⟨b.1,fun e => .inr (b.2 e).symm⟩

theorem square_least :
    IsLeast {a : ℝ | ∃ X Y : ℝ, SquareUniversal X Y ∧ a = X*Y} C := by
  refine ⟨⟨W,H,⟨fun a => optimal_container.free.pack a⟩,rfl⟩,?_⟩
  rintro _ ⟨_,_,h,rfl⟩
  exact h.minimum.1

theorem orthogonal_least :
    IsLeast {a : ℝ | ∃ X Y : ℝ, IsOrthogonalUniversal X Y ∧ a = X*Y} C := by
  refine ⟨⟨W,H,optimal_container,rfl⟩,?_⟩
  rintro _ ⟨_,_,h,rfl⟩
  exact h.free.minimum.1

theorem side_necessary (D d : ℝ) :
    ∃ w h : ℝ, 0 < w ∧ 0 < h ∧ w*h = 1 ∧ ∀ p : Pose, ¬ FitsAt p D d w h := by
  let w := Real.sqrt (D^2+d^2)+1
  have pos : 0 < w := by unfold w; positivity
  have hg : D^2+d^2 < w^2 := by
    unfold w
    linarith only [Real.sq_sqrt (by positivity : 0 ≤ D^2+d^2),Real.sqrt_nonneg (D^2+d^2)]
  refine ⟨w,w⁻¹,pos,inv_pos.mpr pos,mul_inv_cancel₀ pos.ne',fun p h => ?_⟩
  have a : p.toPlane (w/2) 0 ∈ container D d := by
    apply h
    rw [p.mem_body,p.localX_plane,p.localY_plane,abs_of_pos (half_pos pos),abs_zero]
    exact ⟨le_rfl,by positivity⟩
  have b : p.toPlane (-(w/2)) 0 ∈ container D d := by
    apply h
    rw [p.mem_body,p.localX_plane,p.localY_plane,abs_neg,abs_of_pos (half_pos pos),abs_zero]
    exact ⟨le_rfl,by positivity⟩
  have le {x y L : ℝ} (hx : x ∈ Set.Icc 0 L) (hy : y ∈ Set.Icc 0 L) :
      (x-y)^2 ≤ L^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have g := p.distance_sq (p.toPlane (w/2) 0) (p.toPlane (-(w/2)) 0)
  simp only [Pose.localX_plane,Pose.localY_plane] at g
  linarith only [le a.1 b.1,le a.2 b.2,g,hg]

end Universal
