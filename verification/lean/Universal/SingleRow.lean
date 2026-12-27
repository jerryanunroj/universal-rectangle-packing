import Universal.Axis

/-! # The orthogonal comparison in the introduction -/

noncomputable section
open Set Real
namespace Universal.Article

theorem row_length {I : Type} (x : I → ℝ) {s : ℝ} (hs : 0 < s)
    (hl : ∀ i, 0 ≤ x i) (sep : ∀ i j, i ≠ j → x i+s ≤ x j ∨ x j+s ≤ x i)
    (a : Finset I) {D : ℝ} (hn : 0 ≤ D) (hr : ∀ i ∈ a, x i+s ≤ D) :
    a.card * s ≤ D := by
  classical
  induction a using Finset.strongInductionOn generalizing D with
  | _ a ih =>
    rcases a.eq_empty_or_nonempty with rfl|h
    · simpa using hn
    obtain ⟨j,hj,hx⟩ := a.exists_max_image x h
    have u : ∀ i ∈ a.erase j, x i+s ≤ x j := by
      intro i h
      obtain ⟨hne,hi⟩ := Finset.mem_erase.mp h
      exact (sep i j hne).resolve_right (by linarith only [hs,hx i hi])
    have b := ih _ (Finset.erase_ssubset hj) (hl j) u
    rw [← Finset.card_erase_add_one hj,Nat.cast_add,Nat.cast_one]
    linarith only [b,hr j hj]

theorem single_row {s d D : ℝ} {n : ℕ} (hs : 0 < s) (hd : d < 2*s) (hn : 0 ≤ D) :
    Fits {0,π/2} D d (fun _ : Fin n => s) (fun _ => s) → n*s ≤ D := by
  rw [right_angles_iff (fun _ => ⟨hs,hs⟩)]
  rintro ⟨z,f,g⟩
  have e (i : Fin n) : (z i).2 = (s,s) := (f i).1.elim id id
  have u (i : Fin n) : 0 ≤ (z i).1.1 ∧ 0 ≤ (z i).1.2 ∧ (z i).1.1+s ≤ D ∧ (z i).1.2+s ≤ d := by
    simpa only [Inside,e] using (f i).2
  have sep (i j : Fin n) (h : i ≠ j) :
      (z i).1.1+s ≤ (z j).1.1 ∨ (z j).1.1+s ≤ (z i).1.1 := by
    have a := g i j h
    simp only [Separate,e] at a
    rcases a with a|a|a|a
    · exact .inl a
    · exact .inr a
    · linarith only [a,hd,(u i).2.1,(u j).2.2.2]
    · linarith only [a,hd,(u j).2.1,(u i).2.2.2]
  simpa only [Finset.card_fin] using row_length (fun i => (z i).1.1) hs
    (fun i => (u i).1) sep Finset.univ hn (fun i _ => (u i).2.2.1)

end Universal.Article
