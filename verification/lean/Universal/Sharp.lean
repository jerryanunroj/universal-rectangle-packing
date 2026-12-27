import Universal.Main
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! # The exact width for three squares in a strip -/

noncomputable section
open Set
namespace Universal

variable {D d s : ℝ} {n : ℕ}

theorem square_row (hs : 0 < s) (hw : n*s ≤ D) (hh : s ≤ d) :
    Orthogonal D d (square n s) (square n s) := by
  refine ⟨fun i => ((i.val*s,0),(s,s)),fun i => ?_,fun i j h => ?_⟩
  · have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨.inl rfl,by positivity,le_rfl,
      by linarith only [hw,mul_le_mul_of_nonneg_right hi hs.le],by simpa⟩
  · rcases lt_or_gt_of_ne h with a|a
    · have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from a)
      exact .inl (by linarith only [mul_le_mul_of_nonneg_right hi hs.le])
    · have hi : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from a)
      exact .inr (.inl (by linarith only [mul_le_mul_of_nonneg_right hi hs.le]))

theorem square_corner (hs : 0 < s) (hw : 2*s ≤ D) (hh : 2*s ≤ d) :
    Orthogonal D d (square 3 s) (square 3 s) := by
  refine ⟨![((0,0),(s,s)), ((s,0),(s,s)), ((0,s),(s,s))],?_,?_⟩
  · intro i
    fin_cases i <;> simp [square,Oriented,Inside] <;> constructor <;> first | linarith | constructor <;> linarith
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Separate]

def upright (x s : ℝ) : Pose := ⟨x+s/2,s/2,1,0,by norm_num⟩
def diamond (D d s : ℝ) : Pose := ⟨D/2,d-W*s/2,W/2,W/2,by linarith only [Wsq]⟩

theorem upright_body (x s : ℝ) : (upright x s).body s s = Icc x (x+s) ×ˢ Icc 0 s := by
  ext z
  simp only [Pose.mem_body,upright,Pose.localX,Pose.localY,abs_le,mem_prod,mem_Icc,
    one_mul,zero_mul,neg_zero,zero_add,add_zero]
  constructor <;> rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem upright_fit {x : ℝ} (hx : 0 ≤ x) (hw : x+s ≤ D) (hh : s ≤ d) :
    FitsAt (upright x s) D d s s := by
  rw [FitsAt,upright_body]
  exact prod_mono (Icc_subset_Icc hx hw) (Icc_subset_Icc le_rfl hh)

theorem in_diamond {z : Point} (h : z ∈ (diamond D d s).body s s) :
    -(W*s/2) ≤ z.1-D/2 + (z.2-(d-W*s/2)) ∧
    z.1-D/2 + (z.2-(d-W*s/2)) ≤ W*s/2 ∧
    -(W*s/2) ≤ -(z.1-D/2) + (z.2-(d-W*s/2)) ∧
    -(z.1-D/2) + (z.2-(d-W*s/2)) ≤ W*s/2 := by
  rw [Pose.mem_body,abs_le,abs_le] at h
  simp only [diamond,Pose.localX,Pose.localY] at h
  have a := congrArg (fun t => t*s) Wsq
  obtain ⟨⟨l,r⟩,⟨b,t⟩⟩ := h
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ Wpos <;> linarith only [l,r,b,t,a]

theorem diamond_fit (a : W*s ≤ D) (b : W*s ≤ d) : FitsAt (diamond D d s) D d s s := by
  intro z hz
  obtain ⟨p,q,r,t⟩ := in_diamond hz
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem diamond_three (hs : 0 < s) (hd : d < 2*s)
    (hh : (4+2*W)*s-2*d ≤ 3*s) (hw : (4+2*W)*s-2*d ≤ D) :
    Squares D d 3 s := by
  have hv := mul_lt_mul_of_pos_right (by linarith only [Wlo] : 1 < W) hs
  have hh' : W*s ≤ d := by linarith
  have hw' : W*s ≤ D := by linarith
  have w : 2*s ≤ D := by linarith
  let a := upright 0 s
  let b := diamond D d s
  let c := upright (D-s) s
  have ab : DisjointAt a b s s s s := by
    rw [DisjointAt,disjoint_left]
    intro z hz hz'
    obtain ⟨p,_,_,_⟩ := in_diamond (D := D) (d := d) (interior_subset hz')
    unfold a at hz
    rw [upright_body,interior_prod_eq,
      interior_Icc,interior_Icc] at hz
    obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := hz
    linarith only [p,h₁,h₂,hw]
  have bc : DisjointAt b c s s s s := by
    rw [DisjointAt,disjoint_left]
    intro z hz hz'
    obtain ⟨_,_,p,_⟩ := in_diamond (D := D) (d := d) (interior_subset hz)
    unfold c at hz'
    rw [upright_body,interior_prod_eq,interior_Icc,interior_Icc] at hz'
    obtain ⟨⟨h₁,_⟩,⟨_,h₂⟩⟩ := hz'
    linarith only [p,h₁,h₂,hw]
  have ac : DisjointAt a c s s s s := by
    unfold a c DisjointAt
    rw [upright_body,upright_body,interior_prod_eq,interior_prod_eq,
      interior_Icc,interior_Icc,interior_Icc,disjoint_left]
    intro z h₁ h₂
    linarith only [h₁.1.2,h₂.1.1,w]
  have aa : FitsAt a D d s s := upright_fit le_rfl (by linarith) (by linarith)
  have bb : FitsAt b D d s s := diamond_fit hw' hh'
  have cc : FitsAt c D d s s := upright_fit (by linarith) (by linarith) (by linarith)
  refine ⟨![a,b,c],?_,?_⟩
  · intro i
    fin_cases i
    · exact aa
    · exact bb
    · exact cc
  · intro i j h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact ab
    · exact ac
    · exact ab.symm
    · exact (h rfl).elim
    · exact bc
    · exact ac.symm
    · exact bc.symm
    · exact (h rfl).elim

theorem triple_exact (hs : 0 < s) (hh : s ≤ d) (hd : d < 2*s) :
    Squares D d 3 s ↔ min (3*s) ((4+2*W)*s-2*d) ≤ D := by
  refine ⟨triple_width hs hd,fun h => ?_⟩
  rcases le_or_gt (3*s) D with hw|hw
  · exact (square_row (n := 3) hs (by simpa) hh).rotate
  rw [min_le_iff] at h
  have h₁ := h.resolve_left (not_le.mpr hw)
  exact diamond_three hs hd (h₁.trans hw.le) h₁

end Universal
