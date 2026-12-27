import Universal.Work
import Universal.Start

/-! # Assembling the row, the shelf test, and the gap -/

noncomputable section
namespace Universal.Alg

variable {P Q a l : Tiles} {B D u : ℝ} {M : Model} {n : ℕ}
variable {s : Items}

def Canvas.attach {R : Zone} (v : Canvas l R) :
    Canvas l (fun p => R p ∧ p ∈ v.data) :=
  ⟨v.data,v.shapes,v.disjoint,fun _ h => ⟨v.inside _ h,h⟩⟩

def assembleAt {test : ℝ → Prop}
    (row : Canvas l (Tier P 1 test))
    (flat : Canvas Q (Free P B D u)) (g : Plan a (B-width P) u)
    (hp : width P ≤ B) (hd : 1 ≤ D) (hu : 0 ≤ u) (hud : u ≤ D)
    (query : ∀ p ∈ flat.data, test p.y) :
    Plan (l ++ a ++ Q) B D := by
  let joined := row.union (g.atPos (width P) 0) (fun _ _ i j => .inl (i.2.2.1.trans j.1))
  apply joined.join flat.attach
  · intro i j hi hj
    rcases hi with hi | hi
    · by_cases h : j.y < i.h
      · exact .inl ((hi.2.2.2.2 _ (query j hj.2) h).trans hj.1.1)
      · exact .inr (.inr (.inl (by linarith only [hi.2.1,h])))
    · exact .inr (.inr (.inl (by linarith only [hi.2.2.2,hj.1.2.1])))
  · intro i hi
    rcases hi with hi|hi
    · exact ⟨hi.1,hi.2.1.ge,by linarith only [hi.2.2.1,hp],
        by linarith only [hi.2.1,hd,hi.2.2.2.1]⟩
    · exact ⟨(width_nn _).trans hi.1,hi.2.1,by linarith only [hi.2.2.1],
        by linarith only [hi.2.2.2,hud]⟩
  · exact fun _ hz => hz.1.bound hu

theorem equal_width (h : ∀ i ∈ s, i.q.w = i.p.w) : width (pads s) = width (raw s) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.forall_mem_cons] at h
    simp only [pads_cons,width_cons,raw_cons,h.1,ih h.2]

theorem Batch.width_eq {c : ℝ} (x : Batch M n c false l) :
    width (pads x.data) = width l :=
  (equal_width (x.widths rfl)).trans (width_perm x.perm)

theorem Batch.stand {c : ℝ} (x : Batch M n c false l)
    (hw : ∀ p ∈ l, p.w ≤ u) : ∀ p ∈ pads x.data, p.w ≤ u := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  rw [x.widths rfl _ hi]
  exact x.origins hw _ hi

theorem Batch.tall {c : ℝ} (x : Batch M n c false l)
    (hw : ∀ p ∈ l, u ≤ p.h) : ∀ p ∈ pads x.data, u ≤ p.h := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact (x.origins hw _ hi).trans i.high

theorem Batch.both {c : ℝ} (x : Batch M n 1 false P) (y : Batch M n c false Q)
    (hn : 0 < n) (hi : P.length+Q.length ≤ n) (h : Universal.area P+Universal.area Q ≤ 1) :
    Universal.area (pads x.data)+Universal.area (pads y.data) ≤ Universal.area P+Universal.area Q+ε := by
  let a := x.data ++ y.data
  have ha : ∀ i ∈ a, Fair M n i := List.forall_mem_append.mpr ⟨x.fair,y.fair⟩
  have hel : a.length ≤ n := by
    rw [show a.length = x.data.length + y.data.length from List.length_append,x.length_eq,
      y.length_eq]
    exact hi
  have he : Universal.area (raw a) = Universal.area P+Universal.area Q := by
    rw [show raw a = raw x.data ++ raw y.data from raw_append,area_append,area_perm x.perm,
      area_perm y.perm]
  have b := round_budget hn ha hel (he.trans_le h)
  rw [he,show pads a = pads x.data ++ pads y.data from pads_append,area_append] at b
  exact b

def Plan.base {l : Tiles} (base : Base B D) (a : Plan l B D) : Plan l W H :=
  if h : B = W then
    (a.mono h.le (by cases base;exacts [(HW.ne h).elim,le_rfl]))
  else
    (a.swap.mono (by cases base;exacts [le_rfl,(h rfl).elim])
      (by cases base;exacts [le_rfl,(h rfl).elim]))

end Universal.Alg
