import Universal.RAM.Ops

/-! # Charging calls to a decreasing potential

A call can invoke another call, inspect its result, and either return
or make a final tail call. Both children are charged to the same
budget. This permits the two recursive calls of deterministic selection.
The proof also handles scans which pay only for the prefix they consume. -/

noncomputable section
namespace Universal.RAM
open Alg
variable {I J A B D : Type}

def Ctx.reweight (c : Ctx I A) (w : I → ℕ) : Ctx I A := ⟨c.g,c.arg,w⟩

def Makes (c : Ctx I A) (p : I → B → Prop) : Prop :=
  ∃ x : I → B, Has c x ∧ ∀ i, p i (x i)

variable {c : Ctx I A} {p : I → B → Prop}

theorem Has.makes {x : I → B} (a : Has c x) (e : ∀ i, p i (x i)) : Makes c p := ⟨x,a,e⟩

theorem Makes.split {test : I → Prop} [∀ i, Decidable (test i)]
    (h : Has c fun i => decide (test i))
    (u : Makes (c.on test) (fun i => p i.1))
    (v : Makes (c.on fun i => ¬test i) (fun i => p i.1)) : Makes c p := by
  obtain ⟨x,hx,sx⟩ := u
  obtain ⟨y,hy,sy⟩ := v
  refine ⟨fun i => if e : test i then x ⟨i,e⟩ else y ⟨i,e⟩,?_,?_⟩
  · apply h.split
    · exact hx.congr fun i => by simp [i.2]
    · exact hy.congr fun i => by simp [i.2]
  · intro i
    dsimp only
    split
    · exact sx ⟨i,by assumption⟩
    · exact sy ⟨i,by assumption⟩

theorem Makes.ifTrue {test : I → Bool} (h : Has c test)
    (u : Makes (c.on fun i => test i = true) (fun i => p i.1))
    (v : Makes (c.on fun i => test i = false) (fun i => p i.1)) : Makes c p := by
  apply Makes.split (test := fun i => test i = true) (by simpa using h) u
  rw [show (fun i => ¬test i = true) = (fun i => test i = false) by funext i; simp]
  exact v

/-- The two entries in the continuation input are the saved state
and the first child's result. A continuation has no access to the
index used to express the invariant. -/
inductive Entry (c : Ctx I A) (y : I → B) (d : Ctx J (D × B)) (r : J → B ⊕ A)
    (w : I → ℕ) (k : ℕ) (i : I) : B ⊕ D × A → Prop where
  | done (h : w i+1 ≤ k*(c.w i+1)) : Entry c y d r w k i (.inl (y i))
  | back (a : I) (j : J) (e : (d.arg j).2 = y a) (b : r j = .inl (y i))
      (ga : c.g a = c.g i) (gj : d.g j = c.g i)
      (h : w i+1+(d.w j+1)+k*(c.w a+1) ≤ k*(c.w i+1)) :
    Entry c y d r w k i (.inr ((d.arg j).1,c.arg a))
  | again (a : I) (j : J) (z : I) (e : (d.arg j).2 = y a)
      (b : r j = .inr (c.arg z)) (yz : y z = y i)
      (ga : c.g a = c.g i) (gj : d.g j = c.g i) (gz : c.g z = c.g i)
      (h : w i+1+(d.w j+1)+k*(c.w a+1)+k*(c.w z+1) ≤ k*(c.w i+1)) :
    Entry c y d r w k i (.inr ((d.arg j).1,c.arg a))

private theorem dec {a b k : ℕ} (h : k*(a+1) < k*(b+1)) : a < b := by
  by_contra! t
  exact h.not_ge (Nat.mul_le_mul_left _ (Nat.succ_le_succ t))

theorem recursive {y : I → B} {d : Ctx J (D × B)} {r : J → B ⊕ A}
    (w : I → ℕ) (k : ℕ) (cont : Has d r)
    (step : Makes (c.reweight w) (Entry c y d r w k)) : Has c y := by
  obtain ⟨s,⟨p,l,hl⟩,hs⟩ := step
  obtain ⟨q,m,hm⟩ := cont
  let K := l+m+3
  refine ⟨.call p q,K*k,fun i => ?_⟩
  generalize eq : c.w i = u
  induction u using Nat.strong_induction_on generalizing i with
  | ind u ih =>
    subst u
    obtain ⟨t,ht,lt⟩ := hl i
    change t ≤ l*(w i+1) at lt
    change Eval (c.g i) p (c.arg i) (s i) t at ht
    have st : t+3 ≤ K*(w i+1) := by
      unfold K
      rw [add_mul,add_mul]
      omega
    have ct (j : J) : ∃ v, Eval (d.g j) q ((d.arg j).1,(d.arg j).2) (r j) v ∧
        v ≤ K*(d.w j+1) := by
      obtain ⟨v,hv,le⟩ := hm j
      exact ⟨v,hv,le.trans (Nat.mul_le_mul_right _ (by unfold K;omega))⟩
    have s' := hs i
    generalize s i = z at s' ht
    cases s' with
    | done h =>
      exact ⟨_,ht.done,by rw [mul_assoc];exact le_trans (by omega) (Nat.mul_le_mul_left K h)⟩
    | back a j e b ga gj h =>
      obtain ⟨u,hu,lu⟩ := ih (c.w a) (dec (k := k) (by omega)) a rfl
      obtain ⟨v,hv,lv⟩ := ct j
      rw [ga] at hu
      rw [gj,e,b] at hv
      refine ⟨_,ht.back hu hv,?_⟩
      rw [mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_left K h)
      rw [mul_add K _ (k*_ ),mul_add K _ (d.w j+1),← mul_assoc K k]
      omega
    | again a j z e b yz ga gj gz h =>
      obtain ⟨u,hu,lu⟩ := ih (c.w a) (dec (k := k) (by omega)) a rfl
      obtain ⟨v,hv,lv⟩ := ct j
      obtain ⟨t',ht',lt'⟩ := ih (c.w z) (dec (k := k) (by omega)) z rfl
      rw [ga] at hu
      rw [gz,yz] at ht'
      rw [gj,e,b] at hv
      refine ⟨_,ht.again hu hv ht',?_⟩
      rw [mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_left K h)
      rw [mul_add K _ (k*_ ),mul_add K _ (k*_ ),mul_add K _ (d.w j+1),← mul_assoc K k,
        ← mul_assoc K k]
      omega

end Universal.RAM
