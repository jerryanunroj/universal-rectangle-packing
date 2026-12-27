import Universal.RAM.Steps

/-! # The loops have unique results and costs -/

noncomputable section
namespace Universal.RAM
open Alg

section
variable {A : Type} {s t r v w : List A} {i k j : ℕ}

theorem AppendTo.unique (a : AppendTo t s r i) (b : AppendTo t s v j) :
    r = v ∧ i = j := by
  induction a generalizing v j with
  | stop => cases b;exact ⟨rfl,rfl⟩
  | next _ ih =>
    cases b with
    | next h => obtain ⟨rfl,rfl⟩ := ih h;exact ⟨rfl,rfl⟩

theorem Reverse.unique (a : Reverse s t r i) (b : Reverse s t v j) : r = v ∧ i = j := by
  induction a generalizing v j with
  | stop => cases b;exact ⟨rfl,rfl⟩
  | next _ ih =>
    cases b with
    | next h => obtain ⟨rfl,rfl⟩ := ih h;exact ⟨rfl,rfl⟩

theorem SplitAt.unique (a : SplitAt k s t r i) (b : SplitAt k s v w j) :
    t = v ∧ r = w ∧ i = j := by
  induction a generalizing v w j with
  | done | nil => cases b;exact ⟨rfl,rfl,rfl⟩
  | next _ ih =>
    cases b with
    | next h => obtain ⟨rfl,rfl,rfl⟩ := ih h;exact ⟨rfl,rfl,rfl⟩

theorem Clear.unique {x y : Array (List A)} (a : Clear k x) (b : Clear k y) : x = y := by
  induction a generalizing y with
  | zero => cases b;rfl
  | push _ ih =>
    cases b with
    | push h => rw [ih h]

theorem Distribute.unique {x y : Array (List A)} {l : List (ℕ × A)}
    (a : Distribute k l x i) (b : Distribute k l y j) : x = y ∧ i = j := by
  induction a generalizing y j with
  | init t =>
    cases b with
    | init h => exact ⟨t.unique h,rfl⟩
  | push _ e ih | skip _ e ih =>
    cases b with
    | push h f | skip h f =>
      obtain ⟨rfl,rfl⟩ := ih h
      first | exact ⟨rfl,rfl⟩ | omega

theorem Gather.unique {l : List (List A)}
    (a : Gather l r t i) (b : Gather l r v j) : t = v ∧ i = j := by
  induction a generalizing v j with
  | stop => cases b;exact ⟨rfl,rfl⟩
  | more g _ ih =>
    cases b with
    | more h z =>
      obtain ⟨rfl,rfl⟩ := g.unique h
      obtain ⟨rfl,rfl⟩ := ih z
      exact ⟨rfl,rfl⟩

theorem Counting.unique {l : List (ℕ × A)}
    (a : Counting k l t i) (b : Counting k l v j) : t = v ∧ i = j := by
  obtain ⟨s,w⟩ := a
  obtain ⟨s',w'⟩ := b
  obtain ⟨rfl,rfl⟩ := s.unique s'
  obtain ⟨rfl,rfl⟩ := w.unique w'
  exact ⟨rfl,rfl⟩

end

section
variable {n j k a b i u v w : ℕ} {r s x : ℝ}

theorem Count.unique (c : Count k r) (d : Count k s) : r = s := by
  induction c generalizing s with
  | zero => cases d;rfl
  | next _ ih => cases d with | next t => rw [ih t]

theorem Doubles.unique (c : Doubles n a i j k) (d : Doubles n a i u v) : j = u ∧ k = v := by
  induction c generalizing u v with
  | stop =>
    cases d
    · exact ⟨rfl,rfl⟩
    · omega
  | next _ _ ih =>
    cases d with
    | stop => omega
    | next _ t => obtain ⟨rfl,rfl⟩ := ih t; exact ⟨rfl,rfl⟩

theorem Offsets.unique {t m : Array ℕ} (c : Offsets n a b t) (d : Offsets n i j m) :
    a = i ∧ b = j ∧ t = m := by
  induction c generalizing i j m with
  | start => cases d;exact ⟨rfl,rfl,rfl⟩
  | next _ ih =>
    cases d with
    | next h => obtain ⟨rfl,rfl,rfl⟩ := ih h;exact ⟨rfl,rfl,rfl⟩

theorem Write.unique {m : Model} {t p : List ℝ} (c : Write m s n x t) (d : Write m s n x p) :
    t = p := by
  induction c generalizing p with
  | stop => cases d;rfl
  | next _ ih => cases d with | next h => rw [ih h]

theorem Prepare.unique {g : Config} {t p : Tables} (c : Prepare g t i) (d : Prepare g p j) :
    t = p ∧ i = j := by
  cases c with
  | arithmetic r z e h y =>
    cases d with
    | arithmetic r' z' e' h' y' =>
      obtain rfl := r.unique r'
      obtain ⟨rfl,rfl⟩ := z.unique z'
      obtain rfl := e.trans e'.symm
      rw [(h.unique h').2.2,y.unique y']
      exact ⟨rfl,rfl⟩
  | enhanced r e h y =>
    cases d with
    | enhanced r' e' h' y' =>
      obtain rfl := r.unique r'
      obtain rfl := e.trans e'.symm
      rw [(h.unique h').2.2,y.unique y']
      exact ⟨rfl,rfl⟩

theorem Probe.unique {d : Array ℕ} {t : Array ℝ}
    (c : Probe d t x a b i j k) (e : Probe d t x a b i v w) : j = v ∧ k = w := by
  induction c generalizing v w with
  | stop => cases e <;> first | exact ⟨rfl,rfl⟩ | omega
  | left _ r y _ _ ih | right _ r y _ _ ih =>
    cases e with
    | stop => omega
    | left _ r' y' _ z | right _ r' y' _ z =>
      obtain rfl := Option.some.inj (r.symm.trans r')
      obtain rfl := Option.some.inj (y.symm.trans y')
      first | exact ih z | linarith

theorem Access.unique {g : Config} {t : Tables} {u v : ℕ × ℝ}
    (c : Access g t x u i) (d : Access g t x v j) : u = v ∧ i = j := by
  cases c with
  | arithmetic e s h =>
    cases d with
    | arithmetic _ s' h' =>
      obtain ⟨rfl,rfl⟩ := s.unique s'
      exact ⟨congrArg _ (Option.some.inj (h.symm.trans h')),rfl⟩
    | enhanced e' => cases e.symm.trans e'
  | enhanced e a _ _ h =>
    cases d with
    | arithmetic e' => cases e.symm.trans e'
    | enhanced _ a' _ _ h' =>
      obtain rfl := a.trans a'.symm
      exact ⟨congrArg _ (Option.some.inj (h.symm.trans h')),rfl⟩

end
end Universal.RAM
