import Universal.RAM.Verdict

/-! # The visible result of one shelf step -/

noncomputable section
namespace Universal.RAM
open Alg

structure Level where
  g : Config
  P : Tiles
  slow : Bool
  D : ℝ
  a : Cursor P slow D
  B : ℝ
  u : ℝ
  f : Item
  s : Items
  ord : Desc Tile.h (pads (f :: s))
  sm : ∀ p ∈ pads s, p.w ≤ u

def prepend (l : Plot) (s : Option Plot) := s.map (l ++ ·)

namespace Level

def result (i : Level) := sweep i.a i.B i.u i.f i.s i.ord i.sm
def out (i : Level) := picture i.result.result
def z (i : Level) := i.D-i.f.q.h
theorem zle (i : Level) : i.z ≤ i.D := sub_le_self _ i.f.q.hn
def q (i : Level) := i.a.get i.z i.zle
def bad (i : Level) := i.z < i.u ∨ i.B < i.q.val+i.f.q.w
instance (i : Level) : Decidable i.bad := by unfold bad; infer_instance

abbrev Pass := {i : Level // ¬i.bad}

def room (v : Pass) := v.1.B-v.1.q.val-v.1.f.q.w
theorem room_nn (v : Pass) : 0 ≤ room v := by
  have h := v.2
  unfold bad at h
  unfold room
  push Not at h
  linarith
def collect (v : Pass) := Alg.run v.1.s (room v) (room_nn v)
def batch (v : Pass) := v.1.f :: (collect v).head
def rowPlot (v : Pass) := positions (batch v) v.1.q.val v.1.z

def next (v : Pass) (j : Item) (r : Items) (e : (collect v).rest = j :: r) : Level := by
  have eq := (collect v).eq
  rw [e] at eq
  have h := v.1.sm
  have a := v.1.ord
  rw [eq,pads_append] at h
  rw [eq,pads_cons,pads_append] at a
  exact ⟨v.1.g,v.1.P,v.1.slow,v.1.z,v.1.q.next,v.1.B,v.1.u,j,r,
    (List.pairwise_append.mp (List.pairwise_cons.mp a).2).2.1,
    (List.forall_mem_cons.mp (List.forall_mem_append.mp h).2).2⟩

theorem fail (i : Level) (h : i.bad) : i.out = none := by
  rw [out,result,sweep]
  unfold sweepStep
  dsimp only
  unfold bad q z at h
  erw [dite_eq_left h]
  rfl

theorem batch_ortho (v : Pass) : ∀ p ∈ pads (batch v), p.h ≤ v.1.D-v.1.z := by
  have t := v.1.ord
  rw [(collect v).eq,pads_cons,pads_append] at t
  rw [batch,pads_cons,List.forall_mem_cons]
  refine ⟨by unfold z;linarith,fun p hp => ?_⟩
  have := (List.pairwise_cons.mp t).1 p (List.mem_append_left _ hp)
  unfold z
  linarith

theorem last (v : Pass) (e : (collect v).rest = []) : v.1.out = some (rowPlot v) := by
  have h := v.2
  rw [out,result,sweep]
  unfold sweepStep
  dsimp only
  unfold bad q z at h
  erw [dite_eq_right h]
  split
  · refine congrArg Option.some (line_data (batch v) v.1.q.val v.1.z (v.1.D-v.1.z) ?_)
    exact batch_ortho v
  · rename_i j r hr
    cases e.symm.trans hr

theorem continueWith (v : Pass) (j : Item) (r : Items) (e : (collect v).rest = j :: r) :
    v.1.out = prepend (rowPlot v) (next v j r e).out := by
  have h := v.2
  rw [out,result,sweep]
  unfold sweepStep
  dsimp only
  unfold bad q z at h
  erw [dite_eq_right h]
  split
  · rename_i hr
    cases e.symm.trans hr
  · rename_i j' r' hr
    obtain ⟨rfl,rfl⟩ := List.cons.inj (e.symm.trans hr)
    have t : (next v j r e).out = picture (next v j r e).result.result := rfl
    rw [t]
    cases ht : (next v j r e).result.result with
    | no a =>
      unfold result next at ht
      dsimp only at ht
      erw [match_no ht]
      rfl
    | yes a =>
      unfold result next at ht
      dsimp only at ht
      erw [match_yes ht]
      exact congrArg (fun t => some (t ++ a.data))
        (line_data _ _ _ _ (batch_ortho v))

end Level
end Universal.RAM
