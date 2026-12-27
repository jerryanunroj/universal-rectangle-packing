import Universal.RAM.Turn
import Universal.RAM.Steps
import Universal.Details

/-! # The linear-time cut as a standalone program

The input is an unsorted list, a width and a reference height. The
returned lists are on opposite sides of a threshold. If the original
list is sorted, they concatenate in the original order. No grid is
needed. The configuration with zero grid input prohibits lookups. -/

noncomputable section
namespace Universal
open Alg RAM

def PrefixCut (P : Tiles) (L m : ℝ) (a b : Tiles) :=
  (a ++ b).Perm P ∧ (Desc Tile.h P → a ++ b = P) ∧
  (∀ p ∈ a, ∀ q ∈ b, q.h < p.h) ∧
  width a < L-m ∧ (∀ p ∈ a, m < p.h) ∧ (∀ q ∈ b, q.h ≤ L-width a) ∧
  ((L-m)^2 - (L-m-width a)^2)/2 ≤ excess a m

theorem sorted_threshold {P : Tiles} (ord : Desc Tile.h P) (L y : ℝ) :
    P.filter (fun p => decide (L-p.h < y)) ++ P.filter (fun p => !decide (L-p.h < y)) = P := by
  induction P with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨high,o⟩ := List.pairwise_cons.mp ord
    by_cases h : L-p.h < y
    · simpa [List.filter_cons,h] using congrArg (List.cons p) (ih o)
    have no : t.filter (fun p => decide (L-p.h < y)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      simp only [decide_eq_true_eq]
      linarith only [h,high q hq]
    have f := ih o
    rw [no,List.nil_append] at f
    simp [h,no,f]

theorem turn_spec {P : Tiles} {L m : ℝ} (h : m < L) (b : excess P m ≤ (L-m)^2/2) :
    let q := Alg.turn P L m h b
    PrefixCut P L m q.a q.b := by
  let q := Alg.turn P L m h b
  have s : ∃ y : ℝ, q.a = P.filter (fun p => decide (L-p.h < y)) ∧
      q.b = P.filter (fun p => !decide (L-p.h < y)) := by
    unfold q Alg.turn
    refine ⟨_,rfl,rfl⟩
  obtain ⟨y,ha,hb⟩ := s
  refine ⟨q.perm,?_,?_,q.room,q.tall,q.low,q.triangle⟩
  · intro ord
    rw [ha,hb]
    exact sorted_threshold ord L y
  · rw [ha,hb]
    intro p hp r hr
    simp at hp hr
    linarith

structure CutInput where
  P : Tiles
  L : ℝ
  m : ℝ
  lt : m < L
  budget : excess P m ≤ (L-m)^2/2

def turnContext : Ctx CutInput (Tiles × ℝ × ℝ) :=
  ⟨fun _ => cfg .arithmetic 0,fun i => (i.P,i.L,i.m),fun i => i.P.length⟩

theorem linear_turn :
    ∃ (p : Code (Tiles × ℝ × ℝ) (Tiles × Tiles)) (K : ℕ),
    ∀ (P : Tiles) (L m : ℝ), m < L → excess P m ≤ (L-m)^2/2 →
      ∃ a b k, Steps (cfg .arithmetic 0) (tables (cfg .arithmetic 0)) p (P,L,m) (a,b) k 0 ∧
        k ≤ K*(P.length+1) ∧ PrefixCut P L m a b := by
  have size : Size turnContext CutInput.P := Size.of_le fun _ => le_rfl
  have q := turnContext.input.fst.bisection size turnContext.input.snd.fst turnContext.input.snd.snd
    CutInput.lt CutInput.budget
  obtain ⟨p,K,g⟩ := q
  refine ⟨p,3*K,?_⟩
  intro P L m h b
  obtain ⟨t,e,c⟩ := g ⟨P,L,m,h,b⟩
  obtain ⟨k,l,s,d,_⟩ := e.expand
  have z : ∀ {X Y : Type} {p : Code X Y} {x : X} {y : Y} {k l : ℕ},
      Steps (cfg .arithmetic 0) (tables (cfg .arithmetic 0)) p x y k l → l = 0 := by
    intro X Y p x y k l r
    induction r <;> first | rfl | omega | (simp_all [cfg])
  have f := z s
  subst l
  exact ⟨_,_,k,s,by rw [mul_assoc];exact d.trans (Nat.mul_le_mul_left _ c),turn_spec h b⟩

end Universal
