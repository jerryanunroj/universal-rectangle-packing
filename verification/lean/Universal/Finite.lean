import Universal.Columns
import Universal.Wide

/-! # Finite packing theorem -/

noncomputable section
namespace Universal

theorem finite_packing (pieces : List Tile) (sides : ∀ t ∈ pieces, t.valid)
    (budget : area pieces ≤ 1) : Fits pieces W H := by
  by_contra h
  obtain ⟨P,S,T,i⟩ := begin_row pieces sides budget h
  obtain ⟨_,_,_,j⟩ := i.long i.long_only
  obtain ⟨_,pivot⟩ := j.pivot
  obtain ⟨_,_,_,groups⟩ := j.groups i
  exact i.no (groups.placement pivot (groups.room i pivot))

end Universal
