import Universal.Cover

/-! # A single integral comparison for the two cases of the upper stack -/

noncomputable section
open Set
namespace Universal

variable {P N l : Tiles} {Z b w u g d : ℝ} {U : ℝ → ℝ}

theorem over_large (large : ∀ p ∈ N, g < p.w ∧ p.w ≤ p.h) {y : ℝ} (hy : 0 < over N y) :
    g < over N y := by
  by_cases h : ∀ p ∈ N, p.w ≤ y
  · rw [over_zero h] at hy
    exact (lt_irrefl _ hy).elim
  push Not at h
  obtain ⟨p,hp,h⟩ := h
  exact ((large p hp).1.trans_le (large p hp).2).trans_le (over_ge hp h)

theorem over_before (large : ∀ p ∈ N, g < p.w ∧ p.w ≤ p.h)
    (hne : N ≠ []) {y : ℝ} (hy : y < g) : g < over N y := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil N hne
  exact ((large p hp).1.trans_le (large p hp).2).trans_le
    (over_ge hp (hy.trans (large p hp).1))

theorem over_max (large : ∀ p ∈ N, g < p.w) (y : ℝ) :
    over N (max y g) = over N y := by
  induction N with
  | nil => rfl
  | cons p N ih =>
    simp only [List.forall_mem_cons] at large
    simp only [over_cons,max_lt_iff,large.1,and_true,ih large.2]

theorem bonus (large : ∀ p ∈ N, g < p.w ∧ p.w ≤ p.h) (hne : N ≠ [])
    (hu : w ≤ u) (hd : 0 ≤ d) (hg : u-w+d ≤ g)
    (hn : ∀ y, 0 ≤ U y) (high : ∀ y, 0 < y → over N y ≤ U y)
    (P : Tiles) (Z : ℝ) (y : ℝ) (hy : 0 < y) :
    band 0 g (u-w) y + (marks P N Z).indicator (fun _ => d) y ≤ U y := by
  by_cases h : y ∈ marks P N Z
  · rw [indicator_of_mem h,band]
    have x := over_large large h.2.2.1
    split <;> linarith only [x,hg,hu,high y hy]
  rw [indicator_of_notMem h,band]
  split
  · next hy' => linarith only [over_before large hne hy'.2,hg,hd,high y hy]
  · linarith only [hn y]

def rates (P N : Tiles) (Z u b g w d y : ℝ) :=
  band 0 (Z-u) (W-u) y + band b (Z-u) (u-Δ) y +
    (band 0 g (u-w) y + (marks P N Z).indicator (fun _ => d) y)

theorem point_rate (hb : 0 ≤ b) (hw : w ≤ u) (hd : Δ+d ≤ w)
    (ht : ∀ y, b < y → H < block P (Z-y))
    (hn : ∀ y, 0 ≤ U y) (high : ∀ y, 0 < y → over N y ≤ U y)
    (extra : ∀ y, 0 < y →
      band 0 g (u-w) y + (marks P N Z).indicator (fun _ => d) y ≤ U y)
    (cov : ∀ y, 0 < y → y < Z-u →
      W-u + (if y < g then u-w else 0) ≤ block P (Z-y) + U y) (y : ℝ) :
    rates P N Z u b g w d y ≤ rowAt P Z u y + U y := by
  unfold rates rowAt
  by_cases hy : 0 < y
  · by_cases stop : y < Z-u
    · rw [ite_eq_left ⟨hy,stop⟩]
      have a : band 0 (Z-u) (W-u) y = W-u := ite_eq_left ⟨hy,stop⟩
      rw [a]
      by_cases h : b < y
      · rw [show band b (Z-u) (u-Δ) y = u-Δ from ite_eq_left ⟨h,stop⟩]
        unfold Δ
        linarith only [extra y hy, ht y h]
      rw [show band b (Z-u) (u-Δ) y = 0 from ite_eq_right (fun t => h t.1)]
      by_cases m : y ∈ marks P N Z
      · rw [indicator_of_mem m,band]
        have hg := m.2.2.2
        unfold Δ at hd
        split <;> linarith only [hg,hd,hw,high y hy]
      · rw [indicator_of_notMem m]
        simpa only [band,hy,true_and,add_zero] using cov y hy stop
    · have a := extra y hy
      simpa only [band,stop,and_false,ite_false,zero_add] using a
  · have h : y ∉ marks P N Z := fun m => hy m.1
    rw [indicator_of_notMem h]
    have ht : ¬ b < y := fun m => hy (hb.trans_lt m)
    simpa only [band,hy,ht,false_and,ite_false,zero_add] using hn y

theorem rates_cost (P N : Tiles) {Z u b g : ℝ} (hb : 0 ≤ b) (hZ : b ≤ Z-u)
    (hg : 0 ≤ g) (w d : ℝ) : Charge (rates P N Z u b g w d)
      ((W-u)*(Z-u) + (u-Δ)*(Z-u-b) + ((u-w)*g + d*span P N Z)) := by
  have t := ((band_cost (hb.trans hZ) (W-u)).add (band_cost hZ (u-Δ))).add
    ((band_cost hg (u-w)).add (marks_cost P N Z d))
  simp only [sub_zero] at t
  exact t

theorem price (hb : 0 ≤ b) (hZ : b ≤ Z-u) (hg : 0 ≤ g) (hw : w ≤ u) (hd : Δ+d ≤ w)
    (ht : ∀ y, b < y → H < block P (Z-y))
    (charge : Charge U (area l))
    (hn : ∀ y, 0 ≤ U y) (high : ∀ y, 0 < y → over N y ≤ U y)
    (extra : ∀ y, 0 < y →
      band 0 g (u-w) y + (marks P N Z).indicator (fun _ => d) y ≤ U y)
    (cov : ∀ y, 0 < y → y < Z-u →
      W-u + (if y < g then u-w else 0) ≤ block P (Z-y) + U y) :
    (u-Δ)*(Z-u-b) + (u-w)*g + d*span P N Z ≤ slack P W u Z l := by
  have hu := sub_nonneg.mp (hb.trans hZ)
  have h := (rates_cost P N hb hZ hg w d).mono ((rowAt_cost P hu).add charge)
    (point_rate hb hw hd ht hn high extra cov)
  rw [slack_high _ _ _ hu]
  linarith only [h]

theorem empty_price (hb : 0 ≤ b) (hZ : b ≤ Z-u) (hd : Δ ≤ u)
    (ht : ∀ y, b < y → H < block P (Z-y)) (fail : Crash P W u Z u l) :
    (u-Δ)*(Z-u-b) ≤ slack P W u Z l := by
  obtain ⟨U,hU,hn,hcov⟩ := fail.cover le_rfl Z
  have t := price (N := []) (g := 0) (d := 0) hb hZ le_rfl le_rfl (by simpa) ht hU hn
    (fun y _ => hn y)
    (fun y _ => by simpa [band,marks] using hn y)
    (fun y hy h => by simpa using hcov y (by linarith only [hy]) h)
  simpa using t

end Universal
