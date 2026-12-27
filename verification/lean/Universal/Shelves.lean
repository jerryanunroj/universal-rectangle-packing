import Universal.Row

/-! # Shelves with varying width

A failure records the feet of successive shelves and all the pieces
strictly after one leader through the next. The trace contains the data
needed again in the two tests and in the proof about marked lines. -/

noncomputable section
namespace Universal

variable {P l k r : Tiles} {p n : Tile} {B D u v z w : ℝ}

theorem cross (f : Tile → ℝ) (l : Tiles) {c : ℝ} (hc : 0 ≤ c) (h : c < mass f l) :
    ∃ (a : Tiles) (p : Tile) (r : Tiles), l = a ++ p :: r ∧
      mass f a ≤ c ∧ c < mass f a + f p := by
  induction l generalizing c with
  | nil => exact False.elim (not_lt.mpr hc h)
  | cons p l ih =>
    by_cases hp : c < f p
    · exact ⟨[],p,l,rfl,hc,by simpa using hp⟩
    rw [mass_cons] at h
    obtain ⟨a,n,r,rfl,h₁,h₂⟩ := ih (sub_nonneg.mpr (le_of_not_gt hp)) (by linarith)
    exact ⟨p :: a,n,r,rfl,by rw [mass_cons]; linarith, by rw [mass_cons]; linarith⟩

theorem cross_width (l : Tiles) {c : ℝ} (hc : 0 ≤ c) (h : c < width l) :
    ∃ (a : Tiles) (p : Tile) (r : Tiles), l = a ++ p :: r ∧
      width a ≤ c ∧ c < width a + p.w := cross _ _ hc h

/-- The parameters are the height of the bottom of the current shelf
above the base, the width of the leader and the list after it. At a
step, a is exactly the prefix fitting after the current leader. Even
the next piece would use too much width. -/
inductive Crash (P : Tiles) (B u : ℝ) : ℝ → ℝ → Tiles → Prop
  | stop {z w : ℝ} {l : Tiles} (bad : z < u ∨ B < block P z + w) : Crash P B u z w l
  | step {z w : ℝ} {a : Tiles} {n : Tile} {r : Tiles}
      (floor : u ≤ z) (room : block P z + w + width a ≤ B)
      (force : B < block P z + w + width a + n.w)
      (tall : ∀ t ∈ a, n.h ≤ t.h) (short : ∀ t ∈ r, t.h ≤ n.h)
      (small : n.w ≤ u)
      (later : Crash P B u (z - n.h) n.w r) :
      Crash P B u z w (a ++ n :: r)

theorem free_mono (h : Pack l (Free P B z u)) (hz : z ≤ D) : Pack l (Free P B D u) :=
  h.mono fun _ a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.trans hz⟩

theorem free_row (l : Tiles) (floor : u ≤ z) (h : ∀ t ∈ l, t.h ≤ D - z)
    (room : block P z + width l ≤ B) :
    Pack l (fun t => Free P B D u t ∧ z ≤ t.y) := by
  have t : Fits l (width l) (D - z) := Fits.row le_rfl h
  apply (t.atPos (block P z) z).mono
  intro i hi
  exact ⟨⟨(block_anti P hi.2.1).trans hi.1, floor.trans hi.2.1,hi.2.2.1.trans room,
    by linarith only [hi.2.2.2]⟩,hi.2.1⟩

theorem shelves (P : Tiles) (B D u : ℝ) (p : Tile) (l : Tiles)
    (order : Desc Tile.h (p :: l)) (sm : ∀ t ∈ l, t.w ≤ u) :
    Pack (p :: l) (Free P B D u) ∨ Crash P B u (D - p.h) p.w l := by
  by_cases hf : D - p.h < u ∨ B < block P (D - p.h) + p.w
  · exact .inr (.stop hf)
  push Not at hf
  obtain ⟨hfirst,hrest⟩ := List.pairwise_cons.mp order
  by_cases h : width l ≤ B - block P (D - p.h) - p.w
  · left
    apply (free_row (D := D) (p :: l) hf.1 _ _).mono (fun _ hz => hz.1)
    · simp only [List.forall_mem_cons]
      exact ⟨by linarith,fun q hq => by linarith only [hfirst q hq]⟩
    · rw [width_cons]
      linarith
  obtain ⟨a,n,r,rfl,ha,hn⟩ :=
    cross_width l (by linarith only [hf.2] : 0 ≤ B - block P (D-p.h) - p.w) (lt_of_not_ge h)
  simp only [List.forall_mem_append, List.forall_mem_cons] at hfirst sm
  obtain ⟨_,hrest,hsep⟩ := List.pairwise_append.mp hrest
  rcases shelves P B (D-p.h) u n r hrest sm.2.2 with pack|fail
  · have cur : Pack (p :: a) (fun t => Free P B D u t ∧ D - p.h ≤ t.y) := by
      apply free_row _ hf.1
      · simp only [List.forall_mem_cons]
        exact ⟨by linarith,fun q hq => by linarith only [hfirst.1 q hq]⟩
      · rw [width_cons]
        linarith only [ha]
    left
    apply cur.join pack
    · exact fun _ _ i j => .inr (.inr (.inr (j.2.2.2.trans i.2)))
    · exact fun _ i => i.1
    · exact fun _ j => ⟨j.1,j.2.1,j.2.2.1,by linarith only [j.2.2.2,p.hp]⟩
  · exact .inr (.step hf.1 (by linarith only [ha]) (by linarith only [hn]) (fun t ht => hsep t ht n (by simp))
      (List.pairwise_cons.mp hrest).1 sm.2.1 fail)
termination_by l.length
decreasing_by subst_vars; simp; omega

/-- Excess above the basic price. Everything above the shelf bottom
is excluded from the charge before we start. -/
def slack (P : Tiles) (B u z : ℝ) (l : Tiles) :=
  excess P u + area l - excess P (max z u) - (B-u) * max (z-u) 0

theorem slack_low (P l : Tiles) (B : ℝ) (h : z ≤ u) :
    slack P B u z l = area l := by
  rw [slack,max_eq_right h,max_eq_right (sub_nonpos.mpr h)]
  ring

theorem slack_high (P l : Tiles) (B : ℝ) (h : u ≤ z) :
    slack P B u z l = excess P u + area l - excess P z - (B-u)*(z-u) := by
  rw [slack,max_eq_left h,max_eq_left (sub_nonneg.mpr h)]

theorem blocked_gain (l : Tiles) (hu : u < z)
    (bad : z < u ∨ B < block P z + w) :
    area l + (u-w)*(z-u) < slack P B u z l := by
  rw [slack_high _ _ _ hu.le]
  rcases bad with h|h
  · exact (not_lt.mpr hu.le h).elim
  linarith only [block_slice P hu.le, mul_lt_mul_of_pos_right h (sub_pos.mpr hu)]

def stepLen (u z : ℝ) (n : Tile) := min n.h (z-u)
def unused (l : Tiles) (n : Tile) (y : ℝ) :=
  area l + n.area - (width l + n.w)*y

theorem stepLen_nn (n : Tile) (h : u ≤ z) : 0 ≤ stepLen u z n :=
  le_min n.hn (sub_nonneg.mpr h)
theorem stepLen_pos (n : Tile) (h : u < z) : 0 < stepLen u z n :=
  lt_min n.hp (sub_pos.mpr h)
theorem unused_nn (h : ∀ t ∈ l, n.h ≤ t.h) (hy : v ≤ n.h) : 0 ≤ unused l n v := by
  unfold unused Tile.area
  linarith only [floor_area (l := l) (fun t ht => hy.trans (h t ht)),
    mul_le_mul_of_nonneg_left hy n.wn]

theorem gain_step (r : Tiles) (h : u < z)
    (force : B < block P z + w + width l + n.w) :
    (u-w) * stepLen u z n + unused l n (stepLen u z n) +
      slack P B u (z - n.h) r < slack P B u z (l ++ n :: r) := by
  have hz : max (z-n.h) u ≤ z := max_le (by linarith only [n.hp]) h.le
  have ha : z - max (z-n.h) u = stepLen u z n := by
    unfold stepLen
    rcases le_total (z-n.h) u with hx|hx
    · rw [max_eq_right hx, min_eq_right (by linarith)]
    · rw [max_eq_left hx, min_eq_left (by linarith)]
      ring
  have hb : max (z-n.h-u) 0 = z-u-stepLen u z n := by
    rw [← ha]
    rcases le_total (z-n.h) u with hx|hx
    · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_right hx]; ring
    · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left hx]; ring
  have g := block_slice P hz
  rw [ha] at g
  rw [slack_high _ _ _ h.le, area_append, area_cons, slack, hb, unused]
  linarith only [g,mul_lt_mul_of_pos_right force (stepLen_pos n h)]

theorem Crash.nonneg (h : Crash P B u z w l) (hw : w ≤ u) : 0 ≤ slack P B u z l := by
  induction h with
  | @stop z w l bad =>
    rcases le_or_gt z u with hu|hu
    · rw [slack_low _ _ _ hu]; exact area_nn _
    exact (add_nonneg (area_nn l) (mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu.le))).trans
      (blocked_gain l hu bad).le
  | @step z w a n r floor room force tall short small later ih =>
    rcases le_or_gt z u with hu|hu
    · rw [slack_low _ _ _ hu]; exact area_nn _
    exact (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hw) (stepLen_nn n floor))
      (unused_nn tall (min_le_left _ _))) (ih small)).trans (gain_step r hu force).le

theorem Crash.pos (h : Crash P B u z w l) (hw : w ≤ u) (hu : u < z) :
    0 < slack P B u z l := by
  cases h with
  | stop bad =>
    exact (add_nonneg (area_nn l) (mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu.le))).trans_lt
      (blocked_gain l hu bad)
  | @step _ _ a n r floor room force tall _ small later =>
    exact (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hw) (stepLen_nn n floor))
      (unused_nn tall (min_le_left _ _))) (later.nonneg small)).trans_lt (gain_step r hu force)

theorem unused_member (h : ∀ t ∈ l, n.h ≤ t.h) (hy : v ≤ n.h)
    (hp : p ∈ l ++ [n]) : p.w * (p.h - v) ≤ unused l n v := by
  have hh : ∀ t ∈ l ++ [n], v ≤ t.h := by
    simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨fun t ht => hy.trans (h t ht), hy⟩
  have eq : unused l n v = excess (l ++ [n]) v := by
    have hg := area_eq hh
    simp only [area_append, area_cons, area_nil, width_append, width_cons, width_nil, add_zero] at hg
    unfold unused
    linarith only [hg]
  rw [eq, ← max_eq_left (sub_nonneg.mpr (hh p hp))] -- replace the height by its positive part
  exact le_mass hp fun t _ => mul_nonneg t.wn (le_max_right _ _)

/-- The portion of a particular piece that cannot have been charged. -/
theorem residual (hu : u ≤ z) (h : ∀ t ∈ l, n.h ≤ t.h)
    (hs : ∀ t ∈ r, t.h ≤ n.h) (hn : n.w ≤ u)
    (next : Crash P B u (z - n.h) n.w r) (hp : p ∈ l ++ n :: r) :
    p.w * (p.h - stepLen u z n) ≤ unused l n (stepLen u z n) + slack P B u (z-n.h) r := by
  have h₁ : 0 ≤ unused l n (stepLen u z n) := unused_nn h (min_le_left n.h (z-u))
  have h₂ := next.nonneg hn
  rw [← List.singleton_append (x := n), ← List.append_assoc] at hp
  rcases List.mem_append.mp hp with hp|hp
  · exact (unused_member h (min_le_left _ _) hp).trans (le_add_of_nonneg_right h₂)
  rcases le_or_gt (z-n.h) u with h'|h'
  · rw [slack_low P r B h']
    have hg := le_area hp
    unfold Tile.area at hg
    linarith only [h₁,hg,mul_nonneg p.wn (stepLen_nn n hu)]
  · rw [stepLen, min_eq_left (by linarith only [h'])] at h₁ ⊢
    exact (mul_nonpos_of_nonneg_of_nonpos p.wn (sub_nonpos.mpr (hs _ hp))).trans
      (add_nonneg h₁ h₂)

theorem Crash.credit (h : Crash P B u z w l) (hw : w ≤ u) (hu : u < z)
    (hp : p ∈ l) (hpw : u - w ≤ p.w) : (u-w) * p.h < slack P B u z l := by
  cases h with
  | stop bad =>
    have ht := le_area hp
    unfold Tile.area at ht
    linarith only [blocked_gain l hu bad, mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu.le),
      mul_le_mul_of_nonneg_right hpw p.hn, ht]
  | @step _ _ a n r floor room force tall short small later =>
    have g := gain_step r hu force
    rcases le_total p.h (stepLen u z n) with h'|h'
    · have hn : 0 ≤ unused a n (stepLen u z n) := unused_nn tall (min_le_left _ _)
      linarith only [g,hn,later.nonneg small,mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hw)]
    · linarith only [g,residual floor tall short small later hp,
        mul_le_mul_of_nonneg_right hpw (sub_nonneg.mpr h')]

theorem Crash.leftover (h : Crash P B u z w l) (hw : w ≤ u) (hp : p ∈ l) :
    p.w * (p.h - max (z-u) 0) ≤ slack P B u z l := by
  have ha := le_area hp
  unfold Tile.area at ha
  rcases le_or_gt z u with hz|hz
  · rw [max_eq_right (sub_nonpos.mpr hz), sub_zero, slack_low _ _ _ hz]
    exact ha
  rw [max_eq_left (sub_nonneg.mpr hz.le)]
  cases h with
  | stop bad =>
    linarith only [blocked_gain l hz bad, ha, mul_nonneg (sub_nonneg.mpr hw) (sub_pos.mpr hz).le,
      mul_nonneg p.wn (sub_pos.mpr hz).le]
  | @step _ _ a n r floor room force tall short small later =>
    have hs : stepLen u z n ≤ z-u := min_le_right _ _
    linarith only [gain_step r hz force, residual floor tall short small later hp,
      mul_nonneg (sub_nonneg.mpr hw) (stepLen_nn n floor), mul_le_mul_of_nonneg_left hs p.wn]

theorem excess_of_block (h : 0 < block P u) : 0 < excess P u := by
  by_contra! ht
  by_cases hp : ∀ t ∈ P, t.h ≤ u
  · exact not_lt.mpr (block_zero hp).le h
  push Not at hp
  obtain ⟨p,hp,hg⟩ := hp
  have hh : p.w * max (p.h - u) 0 ≤ excess P u :=
    le_mass hp fun t _ => mul_nonneg t.wn (le_max_right _ _)
  exact (not_lt.mpr ht) ((mul_pos p.wp ((sub_pos.mpr hg).trans_le (le_max_left _ _))).trans_le hh)

/-- The strict shelf bound, including failure at exactly the floor. -/
theorem Crash.basic (h : Crash P B u z w l) (hw : w ≤ u) (hb : u < B) :
    (B-u)*(z-u) < excess P u + area l := by
  rcases lt_trichotomy z u with hz|rfl|hz
  · exact (mul_neg_of_pos_of_neg (sub_pos.mpr hb) (sub_neg.mpr hz)).trans_le
      (add_nonneg (excess_nn P u) (area_nn l))
  · rw [sub_self,mul_zero]
    cases h with
    | stop bad =>
      have hh := excess_of_block (P := P) (u := z) (by rcases bad with b|b <;> linarith)
      exact add_pos_of_pos_of_nonneg hh (area_nn _)
    | @step _ _ a n r _ _ _ _ _ _ _ =>
      rw [area_append,area_cons]
      linarith only [excess_nn P z,area_nn a,area_nn r,n.ap]
  · have hs := h.pos hw hz
    rw [slack_high _ _ _ hz.le] at hs
    linarith only [hs,excess_nn P z]

theorem shelf_bound (h : Crash P B u (D-p.h) p.w l) (hw : p.w ≤ u) (hb : u < B)
    (hp : ∀ t ∈ P, u ≤ t.h) :
    width P * u + p.w*p.h + (B-u)*(D-p.h-u) < area P + area (p :: l) := by
  rw [area_eq hp,area_cons,Tile.area]
  linarith only [h.basic hw hb]

theorem shelf_refined {s : ℝ} (h : Crash P B u (D-p.h) p.w l) (hw : p.w ≤ u)
    (hz : u < D-p.h) (hp : ∀ t ∈ P, u ≤ t.h)
    (has : ∃ q ∈ p :: l, q.w = u ∧ q.h = s) :
    width P * u + p.w*p.h + (B-u)*(D-p.h-u) + excess P (D-p.h) + (u-p.w)*s <
      area P + area (p :: l) := by
  obtain ⟨q,hq,rfl,rfl⟩ := has
  have g : (q.w-p.w)*q.h < slack P B q.w (D-p.h) l := by
    rcases List.mem_cons.mp hq with rfl|hq
    · rw [sub_self,zero_mul]
      exact h.pos hw hz
    exact h.credit hw hz hq (sub_le_self _ p.wn)
  rw [slack_high _ _ _ hz.le] at g
  rw [area_eq hp,area_cons,Tile.area]
  linarith only [g]

end Universal
