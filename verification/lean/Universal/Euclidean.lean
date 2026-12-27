import Universal.Request
import Universal.Article

/-! # The origin convention and arbitrary rigid motions

Distances from the center and the midpoint of one edge determine a
point up to a reflection. The images of a reflected pair have to be
different unless the two points were equal. This gives equality of
the whole image with a rotated rectangle, without presupposing a
rigid extension to the plane. -/

noncomputable section
open Set Real
namespace Universal.Request
open Article

def shift (w h : ℝ) (r : Point) : Point := (r.1+w/2,r.2+h/2)

theorem shift_eq (w h : ℝ) :
    shift w h '' rectangle w h = Icc 0 w ×ˢ Icc 0 h := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨u,v⟩,⟨⟨a,b⟩,⟨c,d⟩⟩,e⟩
    simp only [shift,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨⟨by dsimp at *; linarith,by dsimp at *; linarith⟩,
      ⟨by dsimp at *; linarith,by dsimp at *; linarith⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    refine ⟨(x-w/2,y-h/2),?_,by simp [shift]⟩
    simp only [rectangle,mem_prod,mem_Icc]
    dsimp at a b c d
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem original : Original := by
  intro n w h v area
  obtain ⟨x,y,θ,q,inside,apart⟩ := finite n w h v area.le
  let a (i : Fin n) := x i - cos (θ i)*(w i/2) + sin (θ i)*(h i/2)
  let b (i : Fin n) := y i - sin (θ i)*(w i/2) - cos (θ i)*(h i/2)
  have e (i : Fin n) :
      (fun p : Point => (a i + cos (θ i)*p.1 - sin (θ i)*p.2,
        b i + sin (θ i)*p.1 + cos (θ i)*p.2)) '' (Icc 0 (w i) ×ˢ Icc 0 (h i)) =
      placed (w i) (h i) (x i) (y i) (θ i) := by
    rw [← shift_eq,image_image]
    unfold placed
    apply image_congr
    intro p _
    dsimp [a,b,shift]
    congr 1 <;> ring
  exact ⟨a,b,θ,fun i => q i,fun i => by dsimp only; rw [e]; exact inside i,fun i j ne => by
    dsimp only
    rw [e,e]
    exact apart ne⟩

def Preserves (f : Point → Point) (R : Set Point) :=
  ∀ r ∈ R, ∀ s ∈ R,
    ((f r).1-(f s).1)^2 + ((f r).2-(f s).2)^2 = (r.1-s.1)^2 + (r.2-s.2)^2

theorem frame_of_distances {f : Point → Point} {w h : ℝ}
    (hw : 0 < w) (hh : 0 < h) (g : Preserves f (rectangle w h)) :
    ∃ p : Pose, ∀ r ∈ rectangle w h,
      p.localX (f r) = r.1 ∧ (p.localY (f r))^2 = r.2^2 := by
  let o : Point := (0,0)
  let t := w/2
  let e : Point := (t,0)
  have hp := half_pos hw
  have ht : t ≠ 0 := hp.ne'
  have ho : o ∈ rectangle w h :=
    ⟨⟨neg_nonpos.mpr hp.le,hp.le⟩,⟨neg_nonpos.mpr (half_pos hh).le,(half_pos hh).le⟩⟩
  have he : e ∈ rectangle w h := ⟨⟨(neg_nonpos.mpr hp.le).trans hp.le,le_rfl⟩,ho.2⟩
  have h1 : ((f e).1-(f o).1)^2+((f e).2-(f o).2)^2=t^2 := by
    rw [g e he o ho]
    simp [e,o]
  let p : Pose := ⟨(f o).1,(f o).2,((f e).1-(f o).1)/t,((f e).2-(f o).2)/t,by
    rw [div_pow _ t,div_pow ((f e).2-(f o).2) t,← add_div,h1,div_self (pow_ne_zero _ ht)]⟩
  have e₁ : p.localX (f e) = t := by
    dsimp only [p,Pose.localX]
    field_simp
    linarith only [h1]
  have e₂ : p.localY (f e) = 0 := by
    dsimp only [p,Pose.localY]
    field_simp
    ring
  have o₁ : p.localX (f o) = 0 := by simp [p,Pose.localX]
  have o₂ : p.localY (f o) = 0 := by simp [p,Pose.localY]
  refine ⟨p,fun r hr => ?_⟩
  have h0 := (p.distance_sq (f r) (f o)).trans (g r hr o ho)
  have h2 := (p.distance_sq (f r) (f e)).trans (g r hr e he)
  rw [o₁,o₂] at h0
  rw [e₁,e₂] at h2
  simp only [e,o,sub_zero] at h0 h2
  have key : p.localX (f r) = r.1 := by
    apply mul_left_cancel₀ ht
    linarith only [h0,h2]
  rw [key] at h0
  exact ⟨key,add_left_cancel h0⟩

theorem centered_image {f : Point → Point} {w h : ℝ}
    (hw : 0 < w) (hh : 0 < h) (g : Preserves f (rectangle w h)) :
    ∃ p : Pose, f '' rectangle w h = p.body w h := by
  obtain ⟨p,coord⟩ := frame_of_distances hw hh g
  refine ⟨p,?_⟩
  ext z
  rw [p.mem_body]
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨a,b⟩ := coord r hr
    rw [a,(sq_eq_sq_iff_abs_eq_abs _ _).mp b,abs_le,abs_le]
    exact hr
  · rintro ⟨hx,hy⟩
    let r : Point := (p.localX z,p.localY z)
    let s : Point := (p.localX z,-p.localY z)
    have hr : r ∈ rectangle w h := ⟨abs_le.mp hx,abs_le.mp hy⟩
    have hs : s ∈ rectangle w h :=
      ⟨abs_le.mp hx,abs_le.mp (by simpa only [abs_neg] using hy : |-p.localY z| ≤ h/2)⟩
    obtain ⟨a,b⟩ := coord r hr
    obtain ⟨c,d⟩ := coord s hs
    have same (q : Point) (x : p.localX q = p.localX z) (y : p.localY q = p.localY z) : q = z := by
      have t := p.plane_local q
      rwa [x,y,p.plane_local,eq_comm] at t
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with e|e
    · exact ⟨r,hr,same _ a e⟩
    have gap := (p.distance_sq (f r) (f s)).trans (g r hr s hs)
    rw [a,c,e] at gap
    dsimp only [r,s] at b d e gap
    refine ⟨s,hs,same _ c (sub_eq_zero.mp (sq_eq_zero_iff.mp ?_))⟩
    linarith only [d,gap]

variable {I : Type} {w h : I → ℝ} {D d : ℝ}

theorem rigid_iff (v : ∀ i, 0 < w i ∧ 0 < h i) :
    RigidPacking D d w h ↔ Article.Fits univ D d w h := by
  rw [arbitrary]
  constructor
  · rintro ⟨f,dist,inside,apart⟩
    have one (i : I) : ∃ p : Pose,
        f i '' (Icc 0 (w i) ×ˢ Icc 0 (h i)) = p.body (w i) (h i) := by
      rw [← shift_eq,image_image]
      apply centered_image (v i).1 (v i).2
      intro r hr s hs
      have move (z : Point) (hz : z ∈ rectangle (w i) (h i)) :
          shift (w i) (h i) z ∈ Icc 0 (w i) ×ˢ Icc 0 (h i) := by
        rw [← shift_eq]
        exact mem_image_of_mem _ hz
      rw [dist i _ (move r hr) _ (move s hs)]
      simp only [shift,add_sub_add_right_eq_sub]
    choose p hp using one
    refine ⟨p,fun i => ?_,fun i j e => ?_⟩
    · rw [FitsAt,← hp]
      exact inside i
    · rw [DisjointAt,← hp,← hp]
      exact apart i j e
  · rintro ⟨p,inside,apart⟩
    let f (i : I) (r : Point) := (p i).toPlane (r.1-w i/2) (r.2-h i/2)
    have im (i : I) : f i '' (Icc 0 (w i) ×ˢ Icc 0 (h i)) = (p i).body (w i) (h i) := by
      rw [← shift_eq,image_image]
      simp only [f,shift,add_sub_cancel_right]
      obtain ⟨θ,e⟩ := (p i).angle
      rw [e,← placed_eq]
      rfl
    refine ⟨f,fun i r _ s _ => ?_,fun i => ?_,fun i j ne => ?_⟩
    · rw [← (p i).distance_sq]
      simp only [f,Pose.localX_plane,Pose.localY_plane,sub_sub_sub_cancel_right]
    · dsimp only
      rw [im]
      exact inside i
    · dsimp only
      rw [im,im]
      exact apart i j ne

theorem minimum :
    IsLeast {a : ℝ | ∃ D d, AllFinite D d ∧ D*d = a} (sqrt (8/3)) ∧
    ∀ D d, AllFinite D d → D*d = sqrt (8/3) →
      (D = sqrt 2 ∧ d = 2/sqrt 3) ∨ (d = sqrt 2 ∧ D = 2/sqrt 3) := by
  have need (D d : ℝ) (g : AllFinite D d) :=
    finite_necessary (D := D) (d := d) fun n w h v a =>
      (rigid_iff (fun i => And.intro (v i).1 (v i).2.2.1)).mp (g n w h v a)
  refine ⟨⟨⟨W,H,?_,C_eq⟩,?_⟩,fun D d g => (need D d g).2⟩
  · intro n w h v a
    apply (rigid_iff (fun i => And.intro (v i).1 (v i).2.2.1)).mpr
    exact free theorem_one.1 (Fin n) w h v (hasSum_fintype _).summable
      (by rw [tsum_fintype,a])
  · rintro _ ⟨D,d,g,rfl⟩
    exact (need D d g).1

end Universal.Request
