import Universal.Article

/-! # The two descriptions of an orthogonal packing agree

A converse to the interpretation used for the construction. In
particular, touching along a boundary is allowed in either language. -/

noncomputable section
open Set Real
namespace Universal.Article
variable {I : Type} {w h : I → ℝ} {D d : ℝ} {z r : Coord}

theorem read_axis (a b x y θ : ℝ) (t : θ ∈ ({0,π/2} : Set ℝ)) :
    ∃ z : Coord, Oriented a b z ∧ placed a b x y θ = axisBody z := by
  rcases (show θ = 0 ∨ θ = π/2 by simpa using t) with rfl|rfl
  · refine ⟨((x-a/2,y-b/2),a,b),.inl rfl,?_⟩
    ext p
    rw [placed_eq,Pose.mem_body,abs_le,abs_le]
    simp only [axisBody,mem_prod,mem_Icc,Pose.rotate,Pose.localX,Pose.localY,
      cos_zero,sin_zero,zero_mul,one_mul,neg_zero,add_zero,zero_add]
    constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · refine ⟨((x-b/2,y-a/2),b,a),.inr rfl,?_⟩
    ext p
    rw [placed_eq,Pose.mem_body,abs_le,abs_le]
    simp only [axisBody,mem_prod,mem_Icc,Pose.rotate,Pose.localX,Pose.localY,
      cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,neg_one_mul,add_zero,zero_add]
    constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem inside_of_closed (v : 0 < z.2.1 ∧ 0 < z.2.2)
    (g : axisBody z ⊆ container D d) : Inside D d z := by
  have a := le_add_of_nonneg_right (a := z.1.1) v.1.le
  have b := le_add_of_nonneg_right (a := z.1.2) v.2.le
  have ll := g (show z.1 ∈ axisBody z from ⟨left_mem_Icc.mpr a,left_mem_Icc.mpr b⟩)
  have ur := g (show (z.1.1+z.2.1,z.1.2+z.2.2) ∈ axisBody z from
    ⟨right_mem_Icc.mpr a,right_mem_Icc.mpr b⟩)
  exact ⟨ll.1.1,ll.2.1,ur.1.2,ur.2.2⟩

theorem separated_of_disjoint (v : 0 < z.2.1 ∧ 0 < z.2.2) (u : 0 < r.2.1 ∧ 0 < r.2.2)
    (g : Disjoint (interior (axisBody z)) (interior (axisBody r))) : Separate z r := by
  simp only [axisBody,interior_prod_eq,interior_Icc,disjoint_left] at g
  unfold Separate
  by_contra! h
  obtain ⟨a,b,c,e⟩ := h
  have f : max z.1.1 r.1.1 < min (z.1.1+z.2.1) (r.1.1+r.2.1) :=
    max_lt (lt_min (lt_add_of_pos_right _ v.1) b) (lt_min a (lt_add_of_pos_right _ u.1))
  have k : max z.1.2 r.1.2 < min (z.1.2+z.2.2) (r.1.2+r.2.2) :=
    max_lt (lt_min (lt_add_of_pos_right _ v.2) e) (lt_min c (lt_add_of_pos_right _ u.2))
  obtain ⟨x,hx,hx'⟩ := exists_between f
  obtain ⟨y,hy,hy'⟩ := exists_between k
  rw [max_lt_iff] at hx hy
  rw [lt_min_iff] at hx' hy'
  exact @g (x,y) ⟨⟨hx.1,hx'.1⟩,⟨hy.1,hy'.1⟩⟩ ⟨⟨hx.2,hx'.2⟩,⟨hy.2,hy'.2⟩⟩

theorem right_angles_iff (v : ∀ i, 0 < w i ∧ 0 < h i) :
    Fits {0,π/2} D d w h ↔ Orthogonal D d w h := by
  refine ⟨?_,right_angles⟩
  rintro ⟨x,y,θ,t,f,g⟩
  choose z e r using fun i => read_axis (w i) (h i) (x i) (y i) (θ i) (t i)
  have pos (i : I) : 0 < (z i).2.1 ∧ 0 < (z i).2.2 := by
    rcases e i with b|b
    · rw [b]; exact v i
    · rw [b]; exact (v i).symm
  refine ⟨z,fun i => ⟨e i,inside_of_closed (pos i) ?_⟩,fun i j h =>
    separated_of_disjoint (pos i) (pos j) ?_⟩
  · rw [← r]
    exact f i
  · rw [← r,← r]
    exact g h

end Universal.Article
