import Universal.RAM.Recursion

/-! # Branches with restricted domains

One may prove a branch for a simpler description of its inputs.
The two covering implications ensure that the program handles
every possible instance. -/

noncomputable section
namespace Universal.RAM
variable {I J K A B D X : Type} {c : Ctx I A}

theorem Makes.reindex {p : I → B → Prop} (f : J → I) (cover : Function.Surjective f)
    (b : Makes (c.pull f) (fun j => p (f j))) : Makes c p := by
  choose u hu using cover
  obtain ⟨x,hx,ex⟩ := b
  refine ⟨fun i => x (u i),?_,fun i => ?_⟩
  · apply (hx.pull u).relax
    · intro i; simp only [Ctx.pull,hu]
    · intro i; simp only [Ctx.pull,hu]
    · exact Bound.by_le fun i => by simp only [Ctx.pull,hu,le_refl]
  · simpa only [hu] using ex (u i)

theorem Makes.cases {p : I → B → Prop} {b : I → Bool} (h : Has c b)
    (f : J → I) (g : K → I)
    (u : ∀ i, b i = true → ∃ j, f j = i) (v : ∀ i, b i = false → ∃ j, g j = i)
    (a : Makes (c.pull f) (fun j => p (f j)))
    (d : Makes (c.pull g) (fun j => p (g j))) : Makes c p := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := d
  apply Makes.ifTrue h
  · choose r hr using (fun i : {i // b i = true} => u i i.2)
    apply Has.makes (x := fun i => x (r i))
    · apply (hx.pull r).relax
      · intro i; simp only [Ctx.pull,hr]
      · intro i; simp only [Ctx.pull,hr]
      · exact Bound.by_le fun i => by simp only [Ctx.pull,hr,le_refl]
    · intro i
      simpa only [hr] using ex (r i)
  · choose r hr using (fun i : {i // b i = false} => v i i.2)
    apply Has.makes (x := fun i => y (r i))
    · apply (hy.pull r).relax
      · intro i; simp only [Ctx.pull,hr]
      · intro i; simp only [Ctx.pull,hr]
      · exact Bound.by_le fun i => by simp only [Ctx.pull,hr,le_refl]
    · intro i
      simpa only [hr] using ey (r i)

theorem Makes.eq {x : I → B} : Makes c (fun i a => a = x i) ↔ Has c x :=
  ⟨by rintro ⟨_,h,e⟩;exact h.congr e,fun h => h.makes fun _ => rfl⟩

theorem Has.cases {x : I → B} {b : I → Bool} (h : Has c b)
    (f : J → I) (g : K → I)
    (u : ∀ i, b i = true → ∃ j, f j = i) (v : ∀ i, b i = false → ∃ j, g j = i)
    (a : Has (c.pull f) (fun j => x (f j)))
    (d : Has (c.pull g) (fun j => x (g j))) : Has c x :=
  Makes.eq.mp (Makes.cases h f g u v (Makes.eq.mpr a) (Makes.eq.mpr d))

theorem Has.list {s : I → List D} {x : I → B} (h : Has c s)
    (a : Has (c.on (fun i => s i = [])) (fun i => x i.1))
    (d : Has (c.on (fun i => s i ≠ [])) (fun i => x i.1)) : Has c x := by
  apply h.empty.ifTrue
  · exact a.pull (fun i : {i // (s i).isEmpty = true} => ⟨i.1,by simpa using i.2⟩)
  · exact d.pull (fun i : {i // (s i).isEmpty = false} => ⟨i.1,by simpa using i.2⟩)

theorem Makes.list {s : I → List D} {p : I → B → Prop} (h : Has c s)
    (a : Makes (c.on (fun i => s i = [])) (fun i => p i.1))
    (d : Makes (c.on (fun i => s i ≠ [])) (fun i => p i.1)) : Makes c p := by
  exact Makes.cases h.empty (Subtype.val (p := fun i => s i = []))
    (Subtype.val (p := fun i => s i ≠ []))
    (fun i e => ⟨⟨i,by simpa using e⟩,rfl⟩) (fun i e => ⟨⟨i,by simpa using e⟩,rfl⟩) a d

theorem Has.rightNow {x : I → B} (a : Has c x) {f : I → ℕ} (b : Bound (c.reweight f) c.w) :
    Has (c.reweight f) x := a.relax (fun _ => rfl) (fun _ => rfl) b

theorem Has.choose {s : I → Bool} {x y : I → B} (h : Has c s) (a : Has c x) (b : Has c y) :
    Has c (fun i => if s i then x i else y i) := by
  apply h.ifTrue
  · exact a.res.congr fun i => by simp only [i.2,ite_true]
  · exact b.res.congr fun i => by simp only [i.2,Bool.false_eq_true,ite_false]

theorem Has.not {p : I → Prop} [∀ i, Decidable (p i)]
    (h : Has c (fun i => decide (p i))) : Has c (fun i => decide (¬p i)) :=
  h.neg.congr fun _ => by simp

theorem Has.either {p q : I → Prop} [∀ i, Decidable (p i)] [∀ i, Decidable (q i)]
    (h : Has c (fun i => decide (p i))) (b : Has c (fun i => decide (q i))) :
    Has c (fun i => decide (p i ∨ q i)) := (h.or b).congr fun _ => by simp

theorem Has.both {p q : I → Prop} [∀ i, Decidable (p i)] [∀ i, Decidable (q i)]
    (h : Has c (fun i => decide (p i))) (b : Has c (fun i => decide (q i))) :
    Has c (fun i => decide (p i ∧ q i)) := (h.and b).congr fun _ => by simp

end Universal.RAM
