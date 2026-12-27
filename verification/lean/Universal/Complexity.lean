import Universal.Algorithm
import Universal.Indexed
import Mathlib.Algebra.BigOperators.Fin

/-! # Proposition 2, for a labelled unsorted input of length n

The result is the list of placements in the order in which they are
written. Labels form a permutation of 0,...,n-1. In particular the
algorithm never needs to match equal shapes back to the input. -/

noncomputable section
namespace Universal.Alg

variable {M : Model} {n : ℕ} {w h : Fin n → ℝ}

structure Input (w h : Fin n → ℝ) : Prop where
  sides : ∀ i, 0 < w i ∧ w i ≤ 1 ∧ 0 < h i ∧ h i ≤ 1
  total : ∑ i, w i*h i ≤ 1

def record (a : Input w h) (i : Fin n) : Tile :=
  ⟨w i,h i,(a.sides i).1,(a.sides i).2.2.1,i.val⟩

def Correct (w h : Fin n → ℝ) (v : List Place) : Prop :=
  (v.map (fun p => p.label)).Perm (List.range n) ∧
  (∀ z ∈ v, ∃ i : Fin n, z.label = i.val ∧ Oriented (w i) (h i) z.coord ∧
    Inside (Real.sqrt 2) (2/Real.sqrt 3) z.coord) ∧
  ∀ z ∈ v, ∀ y ∈ v, z.label ≠ y.label → Separate z.coord y.coord

structure Output (M : Model) (w h : Fin n → ℝ) where
  positions : List Place
  bill : Bill M n 34
  correct : Correct w h positions

theorem labelled (a : Input w h) (t : Canvas (List.ofFn (record a)) (Box 0 0 W H)) :
    Correct w h t.data := by
  have perm := Multiset.coe_eq_coe.mp t.shapes
  rw [List.map_map,List.map_ofFn] at perm
  refine ⟨?_,?_,?_⟩
  · have v := perm.map Prod.snd
    rw [List.map_map,List.map_ofFn] at v
    have r : List.ofFn (fun i : Fin n => i.val) = List.range n := by ext;grind
    rw [← r]
    exact v
  · intro z hz
    have he := perm.mem_iff.mp (List.mem_map_of_mem hz)
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp he
    have orient : Oriented (w i) (h i) z.coord := by
      have eq : (min (w i) (h i),max (w i) (h i)) = (min z.w z.h,max z.w z.h) :=
        congrArg Prod.fst hi
      unfold Oriented Place.coord
      grind
    exact ⟨i,congrArg Prod.snd hi.symm,orient,by
      simpa only [Inside,Box,zero_add,Place.coord,W,H] using t.inside _ hz⟩
  · let _ : Std.Symm Apart := ⟨fun _ _ h => h.symm⟩
    exact fun _ hz _ hy h => t.disjoint.forall hz hy (fun e => h (congrArg (fun z => z.label) e))

/-- The two models share all the constructions except for the grid. -/
def construct (M : Model) (w h : Fin n → ℝ) (a : Input w h) : Output M w h := by
  let l := List.ofFn (record a)
  have val : ∀ p ∈ l, p.w ≤ 1 ∧ p.h ≤ 1 := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨(a.sides i).2.1,(a.sides i).2.2.2⟩
  have ha : area l ≤ 1 := by
    unfold l
    rw [area,mass,List.map_ofFn,List.sum_ofFn]
    exact a.total
  let r := solve M l val ha
  have eq : l.length = n := List.length_ofFn
  let cost : Bill M n 33 :=
    ⟨r.bill.ticks,r.bill.probes,r.bill.linear.trans (by rw [eq]),r.bill.lookup.trans (by rw [eq])⟩
  exact ⟨r.val.output.data,cost.plus (.scans M n 4),labelled a r.val.output⟩

/-- The cost of probes, counted with constant auxiliary registers,
is included in time. Ordinary allocated cells are bounded in total,
even without storage reuse. -/
theorem complexity (M : Model) (a : Input w h) :
    let out := construct M w h a
    Correct w h out.positions ∧
    out.bill.time ≤ (200000000+18)*34*(n+1)*rate M n ∧
    out.bill.space ≤ (200000000*34+10)*(n+1) :=
  ⟨(construct M w h a).correct,Bill.time_bound _,Bill.space_bound _⟩

theorem proposition_two :
    ∃ K : ℕ, ∀ (n : ℕ) (w h : Fin n → ℝ) (a : Input w h),
      let ordinary := construct .arithmetic w h a
      let enhanced := construct .floor w h a
      Correct w h ordinary.positions ∧ Correct w h enhanced.positions ∧
      ordinary.bill.time ≤ K*(n+1)*(1 + Nat.log 2 (Nat.log 2 n+1)) ∧
      enhanced.bill.time ≤ K*(n+1) ∧
      ordinary.bill.space ≤ K*(n+1) ∧ enhanced.bill.space ≤ K*(n+1) := by
  refine ⟨(200000000+18)*34,?_⟩
  intro n w h a
  have u := complexity .arithmetic a
  have v := complexity .floor a
  have h₀ : 200000000*34+10 ≤ (200000000+18:ℕ)*34 := by decide
  have hl := Nat.mul_le_mul_right (n+1) h₀
  refine ⟨u.1,v.1,u.2.1,?_,u.2.2.trans hl,v.2.2.trans hl⟩
  simpa only [rate,mul_one] using v.2.1

end Universal.Alg
