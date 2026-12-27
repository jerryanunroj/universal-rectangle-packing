import Universal.EdgeExample
import Universal.Profiles

/-! # The two stacks and their marked interval

The top squares in the first drawing are only a trial. The layout
below is the final one, including both of the small pieces that the
drawing omits. Lengths are in the original scale. -/

noncomputable section
open Set MeasureTheory
namespace Universal.Figures.Stacks

def P := [cm 4 98,cm 39 71,cm 36 45,cm 37 45]
def N := [cm 28 28,cm 26 26]
def Q := cm 45 45 :: (N ++ [cm 1 30,cm 4 5])
def Z₀ := H-0.45
def b := Z₀-0.45
def a := W-0.45-Z₀-0.04

theorem dimensions :
    area (P ++ Q) = 0.9981 ∧ width P = 1.16 ∧ H < 1.16 ∧
    1.16 ≤ W ∧ W < 1.16 + 0.45 ∧ block P Z₀ = 0.43 ∧
    W < 0.43 + 0.99 ∧ H < 0.45+0.26+0.45 ∧
    H < 0.28+0.26+0.39+0.36 ∧ W-0.45 < 0.98 ∧
    0.2195 < a ∧ a < 0.2196 := by
  have x : Z₀ < 0.98 := by unfold Z₀;linarith only [Hhi]
  have y : Z₀ < 0.71 := by unfold Z₀;linarith only [Hhi]
  have z : 0.45 < Z₀ := by unfold Z₀;linarith only [Hlo]
  norm_num [P,Q,N,cm,Tile.area,a]
  simp only [ite_eq_left (show Z₀ < 49/50 by linarith),
    ite_eq_left (show Z₀ < 71/100 by linarith),ite_eq_right (show ¬Z₀ < 9/20 by linarith)]
  unfold Z₀
  repeat' apply And.intro
  all_goals linarith only [Hlo,Hhi,Wlo,Whi]

theorem profiles (y : ℝ) (h : 0 ≤ y) :
    block P (Z₀-y) = (if b < y then 1.16 else 0.43) ∧
    over N y = (if y < 0.26 then 0.54 else if y < 0.28 then 0.28 else 0) := by
  norm_num [P,N,cm,b,Z₀]
  constructor <;> split_ifs <;> linarith [Hhi]

theorem same_line : block P (Z₀-0.13) = 0.43 ∧ over N 0.13 = 0.54 := by
  rw [(profiles 0.13 (by norm_num)).1,(profiles 0.13 (by norm_num)).2]
  rw [ite_eq_right (by unfold b Z₀;linarith only [Hlo] : ¬b < 0.13)]
  norm_num

theorem marked : marks P N Z₀ = Ioo b 0.28 := by
  have hb : 0 < b := by unfold b Z₀;linarith only [Hlo]
  have hz : 0.28 < Z₀ := by unfold Z₀;linarith only [Hlo]
  ext y
  change (0 < y ∧ y < Z₀ ∧ 0 < over N y ∧ H ≤ block P (Z₀-y)+over N y) ↔ b < y ∧ y < 0.28
  by_cases hy : 0 < y
  · obtain ⟨h₁,h₂⟩ := profiles y hy.le
    have hh := Hhi
    have hl := Hlo
    rw [h₁,h₂]
    split_ifs <;> constructor <;> intro t <;> (repeat' apply And.intro) <;> linarith
  · simp only [hy,false_and,false_iff]
    exact fun t => hy (hb.trans t.1)

theorem marks_width :
    span P N Z₀ = 0.28-b ∧ 0.0252 < span P N Z₀ ∧ span P N Z₀ < 0.0254 ∧
    span P N Z₀ < a := by
  rw [span,marked,Real.volume_real_Ioo,max_eq_left (show 0 ≤ 0.28-b by
    unfold b Z₀;linarith only [Hhi])]
  unfold b a Z₀
  exact ⟨rfl,by linarith only [Hhi],by linarith only [Hlo],by linarith only [Wlo]⟩

def drawing : List Place :=
  [⟨cm 4 98,0,0⟩,⟨(cm 39 71).turn,0.04,0⟩,⟨(cm 36 45).turn,0.04,0.39⟩,
   ⟨(cm 37 45).turn,W-0.45,0⟩,⟨cm 45 45,W-0.45,0.37⟩,
   ⟨cm 28 28,W-0.73,H-0.28⟩,⟨cm 26 26,W-0.71,H-0.54⟩,
   ⟨(cm 1 30).turn,0.04,0.75⟩,⟨cm 4 5,W-0.45,0.82⟩]

set_option maxHeartbeats 500000 in
theorem layout :
    bag (drawing.map Place.toTile) = bag (P ++ Q) ∧
    drawing.Pairwise Apart ∧ ∀ z ∈ drawing, Box 0 0 W H z := by
  refine ⟨by simp only [drawing,P,Q,N,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    bag_cons,bag_nil,Tile.turn_shape],?_,?_⟩
  · norm_num [drawing,List.pairwise_cons,List.forall_mem_cons,Apart,cm]
    repeat' apply And.intro
    all_goals first
      | left; linarith only [Wlo,Hlo]
      | right; solve
        | linarith only [Wlo,Hlo]
        | left; linarith only [Wlo,Hlo]
        | right; first | linarith only [Wlo,Hlo] | left; linarith only [Wlo,Hlo]
  · norm_num [drawing,List.forall_mem_cons,Box,cm]
    repeat' apply And.intro
    all_goals linarith only [Wlo,Hlo]

end Universal.Figures.Stacks
