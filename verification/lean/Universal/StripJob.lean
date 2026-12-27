import Universal.Join

/-! # Both strip operations, with actual coordinates -/

noncomputable section
namespace Universal.Alg

variable {l : Tiles} {s : Items} {u b r : ℝ} {M : Model} {n : ℕ}

def thinStrip (M : Model) (n : ℕ) (s : Items) (r b : ℝ) (hr : 0 < r)
    (len : s.length ≤ n) (ord : Desc Tile.h (pads s))
    (h : ∀ p ∈ pads s, p.h ≤ p.w ∧ p.w ≤ r/2)
    (target : 2*area (pads s)+r^2/8 ≤ b*r) : Job M n 1 (Plan (raw s) r b) := by
  match s with
  | [] => exact ⟨.nil,.scans M n 1⟩
  | i :: s =>
    have hl := List.forall_mem_cons.mp h
    let a := Cursor.start [] false (b+r/2) (fun _ => .nil)
    let w := sweep a r (r/2) i s ord (fun p hp => (hl.2 p hp).2)
    refine ⟨?_,sweepBill w (Nat.zero_le _) (by rw [List.length_cons] at len; omega) (by simp)⟩
    cases w.result with
    | yes pack =>
      refine Canvas.fromBox (x := 0) (y := r/2) (pack.mono ?_)
      intro p hp
      rw [Free,block_nil] at hp
      exact ⟨hp.1,hp.2.1,by simpa using hp.2.2.1,by linarith only [hp.2.2.2]⟩
    | no fail =>
      exfalso
      have g := shelf_bound fail hl.1.2 (by linarith) (by simp)
      rw [area_nil,width_nil] at g
      rw [pads_cons] at target
      linarith only [g,target,mul_le_mul_of_nonneg_right hl.1.1 i.q.hn,sq_nonneg (i.q.h-r/4)]

theorem selected_height (s : Items) : height (raw s) ≤ height (pads s) := by
  induction s with
  | nil => exact le_rfl
  | cons i s ih => exact add_le_add i.high ih

theorem filter_order (s : Items) (p : Item → Bool) (o : Desc Tile.h (pads s)) :
    Desc Tile.h (pads (s.filter p)) :=
  List.pairwise_map.mpr ((List.pairwise_map.mp o).sublist List.filter_sublist)

def stripSorted (M : Model) (n : ℕ) (s : Items) (r u b : ℝ)
    (hr : 0 < r) (hu : r ≤ u) (len : s.length ≤ n) (o : Desc Tile.h (pads s))
    (h : ∀ p ∈ pads s, p.h ≤ p.w ∧ p.w ≤ u)
    (target : 2*area (pads s)+r^2/8 ≤ b*r) : Job M n 2 (Plan (raw s) u b) := by
  let f := fun i : Item => decide (r/2 ≤ i.q.w)
  let a := s.filter f
  let c := s.filter fun i => !f i
  have perm : (a ++ c).Perm s := List.filter_append_perm f s
  have pt : (pads a ++ pads c).Perm (pads s) := pads_append ▸ perm.map Item.q
  have ha : ∀ p ∈ pads a, r/2 ≤ p.w := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hc : ∀ p ∈ pads c, p.h ≤ p.w ∧ p.w ≤ r/2 := by
    intro p hp
    refine ⟨(h _ (pt.mem_iff.mp (List.mem_append_right _ hp))).1,?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact (lt_of_not_ge (by simpa [f] using (List.mem_filter.mp hi).2 : ¬ r/2 ≤ i.q.w)).le
  rw [← area_perm pt,area_append] at target
  have left : 2*area (pads c)+r^2/8 ≤ (b-height (pads a))*r := by
    linarith only [target,side_area ha]
  have pos : 0 ≤ b-height (pads a) := nonneg_of_mul_nonneg_left
    (by linarith only [left,area_nn (pads c),sq_nonneg r]) hr
  have top := thinStrip M n c r (b-height (pads a)) hr
    ((List.length_filter_le _ _).trans len) (filter_order _ _ o) hc left
  have bot : Plan (raw a) u (height (pads a)) := by
    apply Plan.stack _ (selected_height _)
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact i.wide.trans (h i.q (pt.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem hi)))).2
  refine ⟨(bot.above (top.val.mono hu le_rfl) (height_nn _) pos
    (by linarith : height (pads a)+(b-height (pads a)) ≤ b)).perm ?_,
    top.bill.plus (.scans M n 20)⟩
  rw [← raw_append]
  exact perm.map Item.p

def exactStrip (M : Model) (n : ℕ) (l : Tiles) (r u b : ℝ) (hr : 0 < r) (hu : r ≤ u)
    (len : l.length ≤ n) (few : Few l)
    (h : ∀ p ∈ l, p.w ≤ p.h ∧ p.h ≤ u)
    (target : 2*area l+r^2/8 ≤ b*r) : Job M n 3 (Plan l u b) := by
  let a := flat l
  let z := bands a (a.map Tile.h)
  have len' : a.length ≤ n := by simpa [a,flat]
  have sm : (a.map Tile.h).length ≤ limit := by simpa [a,flat,Few] using few
  have s := stripSorted M n (z.data.map unchanged) r u b hr hu
    (by rw [List.length_map,z.perm.length_eq]; exact len')
    (by rw [pads_unchanged];exact z.exact)
    (by
      rw [pads_unchanged]
      intro p hp
      exact h _ (mem_flat.mp (z.perm.mem_iff.mp hp)))
    (by rw [pads_unchanged,area_perm z.perm,show area a = area l from area_flat];exact target)
  refine ⟨s.val.congr ?_,(z.bill len' sm).plus s.bill⟩
  rw [raw_unchanged,bag_perm z.perm];exact bag_flat

def roundStrip (g : Grid M n) (l : Tiles) (u b : ℝ) (hu : 0 < u) (hu' : u ≤ 1)
    (len : l.length ≤ n) (total : area l ≤ 1)
    (h : ∀ p ∈ l, p.w ≤ p.h ∧ p.h ≤ u)
    (target : 2*(area l+ε)+u^2/8 ≤ b*u) : Job M n 3 (Plan l u b) := by
  have w : ∀ p ∈ flat l, p.w ≤ u := fun p hp => (h _ (mem_flat.mp hp)).2
  let a := batch g true u hu' (flat l)
    (fun p hp => ⟨(w p hp).trans hu', (h _ (mem_flat.mp hp)).1.trans (w p hp),
      fun _ => (h _ (mem_flat.mp hp)).1⟩)
  have len' : (flat l).length ≤ n := by simpa [flat]
  have t := a.area g.npos len' (by rwa [area_flat])
  rw [area_flat] at t
  let s := stripSorted M n a.data u u b hu le_rfl (a.length_eq.trans_le len') a.order
    (a.thickness rfl w) (by linarith only [t,target])
  exact ⟨s.val.congr ((bag_perm a.perm).trans bag_flat),(a.bill len').plus s.bill⟩

end Universal.Alg
