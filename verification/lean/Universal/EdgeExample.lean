import Universal.Wide

/-! # The eight rectangles of the right-column example

Use actual dimensions, with the labels in the figure measured
in hundredths. Every inequality about a radical is strict. -/

noncomputable section
namespace Universal.Figures

def cm (a b : ℕ) (ha : 0 < a := by decide) (hb : 0 < b := by decide) : Tile :=
  ⟨a/100,b/100,by positivity,by positivity,0⟩

namespace Edge
def P := [cm 2 85,cm 24 61,cm 31 57,cm 30 57]
def Q := [cm 55 55,cm 31 31,cm 30 30,cm 1 3]
def c := W-1.16
def y := W-1.40

theorem dimensions :
    area (P ++ Q) = 1 ∧ width P = 0.87 ∧ H-0.55 < 0.61 ∧
    H-0.87 < 0.30 ∧ W-0.87 < 0.55 ∧ 0 < y ∧ y < 0.02 ∧ c-y = 0.24 := by
  norm_num [P,Q,cm,Tile.area,c,y]
  constructor <;> repeat' first | constructor | linarith only [Wlo,Whi,Hhi]

theorem raise :
    10000*excess P 0.55 = 326 ∧
    323.05 < 10000*c^2/2 ∧ 10000*c^2/2 < 323.15 ∧
    10000*excess P (0.55+y) = 326 - 87*(100*y) ∧
    202.25 < 10000*excess P (0.55+y) ∧ 10000*excess P (0.55+y) < 202.35 ∧
    10000*(c-y)^2/2 = 288 := by
  have hy : y < 0.02 := by unfold y;linarith only [Whi]
  have shifted : 10000*excess P (0.55+y) = 326 - 87*(100*y) := by
    simp only [P,cm,excess_cons,excess_nil]
    norm_num
    simp only [max_eq_left (show 0 ≤ 17/20-(11/20+y) by linarith),
      max_eq_left (show 0 ≤ 61/100-(11/20+y) by linarith),
      max_eq_left (show 0 ≤ 57/100-(11/20+y) by linarith)]
    ring
  rw [shifted]
  refine ⟨?_,?_,?_,rfl,?_,?_,?_⟩
  · norm_num [P,cm]
  all_goals simp only [c,y]; linarith only [Wsq,Wlo,Whi]

def drawing : List Place :=
  [⟨cm 2 85,0,0⟩,⟨(cm 24 61).turn,0.02,0⟩,⟨(cm 31 57).turn,0.02,0.24⟩,
   ⟨(cm 30 57).turn,0.02,0.55⟩,⟨cm 55 55,W-0.61,0⟩,⟨cm 31 31,W-0.31,0.55⟩,
   ⟨cm 30 30,W-0.61,0.55⟩,⟨(cm 1 3).turn,0.02,0.85⟩]

theorem layout :
    bag (drawing.map Place.toTile) = bag (P ++ Q) ∧
    drawing.Pairwise Apart ∧ ∀ z ∈ drawing, Box 0 0 W H z := by
  refine ⟨by simp only [drawing,P,Q,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    bag_cons,bag_nil,Tile.turn_shape],?_,?_⟩
  · norm_num [drawing,List.pairwise_cons,List.forall_mem_cons,Apart,cm]
    repeat' apply And.intro
    all_goals first | linarith only [Wlo] | left; linarith only [Wlo] | right; linarith only [Wlo]
  · norm_num [drawing,List.forall_mem_cons,Box,cm]
    repeat' apply And.intro
    all_goals linarith only [Wlo,Hlo]

end Edge
end Universal.Figures
