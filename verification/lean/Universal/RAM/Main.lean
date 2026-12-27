import Universal.RAM.Algorithm
import Universal.RAM.Unique

/-! # Proposition 2 with a uniform program and operational costs

The input and the fixed scratch registers are charged separately.
Preparation is charged once, even on the empty input. A program
returns a labelled list of actual lower left corners and oriented
side lengths. -/

noncomputable section
namespace Universal.RAM
open Alg

def Executes (g : Config) (p : Code Tiles Plot) (l : Tiles) (y : Plot) (time space : ℕ) : Prop :=
  ∃ t k a b, Prepare g t k ∧ Steps g t p l y a b ∧
    time = l.length+1+k+a+b ∧ space = l.length+1+k+a

theorem Executes.unique {g : Config} {p : Code Tiles Plot} {l : Tiles} {y z : Plot}
    {i j u v : ℕ} (a : Executes g p l y i j) (d : Executes g p l z u v) :
    y = z ∧ i = u ∧ j = v := by
  obtain ⟨t,k,_,_,h,b,rfl,rfl⟩ := a
  obtain ⟨t',k',_,_,h',b',rfl,rfl⟩ := d
  obtain ⟨rfl,rfl⟩ := h.unique h'
  obtain ⟨_,e,_⟩ := prepare g
  obtain rfl := (e.unique h).1
  obtain ⟨rfl,rfl,rfl⟩ := b.unique b'
  exact ⟨rfl,rfl,rfl⟩

theorem Eval.execute {g : Config} {p : Code Tiles Plot} {l : Tiles} {y : Plot} {i K : ℕ}
    (h : Eval g p l y i) (len : l.length = g.n) (bound : i ≤ K*(g.n+1)) :
    ∃ t s, Executes g p l y t s ∧ t ≤ (400001+21*K)*(g.n+1)*rate g.m g.n ∧
      s ≤ (400001+21*K)*(g.n+1) := by
  obtain ⟨a,b,r,ha,hb⟩ := h.expand
  obtain ⟨k,w,hw⟩ := prepare g
  refine ⟨_,_,⟨_,_,_,_,w,r,rfl,rfl⟩,?_,?_⟩
  · have ordinary : l.length+1+k+a ≤ (400001+3*K)*(g.n+1) := by
      rw [add_mul,mul_assoc]
      omega
    have probes : b ≤ (18*K)*(g.n+1)*rate g.m g.n := by
      apply hb.trans
      apply (Nat.mul_le_mul_left _ bound).trans
      exact le_of_eq (by ring)
    have o := ordinary.trans (Nat.le_mul_of_pos_right _ (rate_pos g.m g.n))
    rw [show 400001+21*K = 400001+3*K+18*K by omega,add_mul,add_mul]
    exact Nat.add_le_add o probes
  · rw [add_mul,mul_assoc]
    omega

/-- Both costs include initialization. The code is fixed before the
model, the number of pieces, the two input vectors and their proofs
of admissibility are supplied. -/
theorem program :
    ∃ p : Code Tiles Plot, ∃ K : ℕ, ∀ (m : Model) (n : ℕ) (w h : Fin n → ℝ) (a : Input w h),
      ∃ t s, Executes (cfg m n) p (List.ofFn (record a)) (construct m w h a).positions t s ∧
        Correct w h (construct m w h a).positions ∧ t ≤ K*(n+1)*rate m n ∧ s ≤ K*(n+1) := by
  obtain ⟨p,K,b⟩ := uniform
  refine ⟨p,400001+21*K,?_⟩
  intro m n w h a
  obtain ⟨i,hi,ht⟩ := b m n w h a
  obtain ⟨t,s,r,e,f⟩ := hi.execute (K := K) List.length_ofFn ht
  exact ⟨t,s,r,(construct m w h a).correct,e,f⟩

/-- The same syntax suffices in both models. In the arithmetic model
the grid instruction is expanded by binary search. The second model
uses floor only with a certified operand in the allowed interval. -/
theorem proposition_two :
    ∃ p : Code Tiles Plot, ∃ K : ℕ, ∀ (n : ℕ) (w h : Fin n → ℝ) (a : Input w h),
      let input := List.ofFn (record a)
      (∃ y t s, Executes (cfg .arithmetic n) p input y t s ∧ Correct w h y ∧
        t ≤ K*(n+1)*(1+Nat.log 2 (Nat.log 2 n+1)) ∧ s ≤ K*(n+1)) ∧
      (∃ y t s, Executes (cfg .floor n) p input y t s ∧ Correct w h y ∧
        t ≤ K*(n+1) ∧ s ≤ K*(n+1)) := by
  obtain ⟨p,K,b⟩ := program
  refine ⟨p,K,?_⟩
  intro n w h a
  obtain ⟨t,s,r,e,f,g⟩ := b .floor n w h a
  exact ⟨⟨_,b .arithmetic n w h a⟩,
    ⟨_,t,s,r,e,by simpa only [rate,mul_one] using f,g⟩⟩

end Universal.RAM
