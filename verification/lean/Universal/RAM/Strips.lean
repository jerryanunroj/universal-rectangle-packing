import Universal.RAM.Thin

/-! # Exact and rounded strip operations -/

noncomputable section
namespace Universal.RAM
open Alg

def wide (r : ℝ) (i : Item) := decide (r/2 ≤ i.q.w)
def lower (s : Items) (r : ℝ) := s.filter (wide r)
def upper (s : Items) (r : ℝ) := s.filter (fun t => !wide r t)

section
variable {M : Model} {n : ℕ} {s : Items} {r u b : ℝ}
    (hr : 0 < r) (hu : r ≤ u) (len : s.length ≤ n) (o : Desc Tile.h (pads s))
    (h : ∀ p ∈ pads s, p.h ≤ p.w ∧ p.w ≤ u)
    (t : 2*area (pads s)+r^2/8 ≤ b*r)

theorem sorted_eq
    (n' : (upper s r).length ≤ n) (o' : Desc Tile.h (pads (upper s r)))
    (h' : ∀ p ∈ pads (upper s r), p.h ≤ p.w ∧ p.w ≤ r/2)
    (t' : 2*area (pads (upper s r))+r^2/8 ≤ (b-height (pads (lower s r)))*r) :
    (stripSorted M n s r u b hr hu len o h t).val.output.data =
      above (stack (raw (lower s r)))
        (thinStrip M n (upper s r) r (b-height (pads (lower s r))) hr n' o' h' t').val.output.data
        (height (pads (lower s r))) := by
  have hw : ∀ p ∈ raw (lower s r), p.w ≤ u := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact i.wide.trans (h i.q (List.mem_map_of_mem (List.mem_filter.mp hi).1)).2
  exact congrArg (fun l => above l
    (thinStrip M n (upper s r) r (b-height (pads (lower s r))) hr n' o' h' t').val.output.data
    (height (pads (lower s r)))) (stack_eq hw (selected_height _))

include h in
theorem upper_h : ∀ p ∈ pads (upper s r), p.h ≤ p.w ∧ p.w ≤ r/2 := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact ⟨(h _ (List.mem_map_of_mem (List.mem_filter.mp hi).1)).1,
    (lt_of_not_ge (by simpa [wide] using (List.mem_filter.mp hi).2 : ¬r/2 ≤ i.q.w)).le⟩

include t in
theorem upper_t : 2*area (pads (upper s r))+r^2/8 ≤ (b-height (pads (lower s r)))*r := by
  have a : ∀ p ∈ pads (lower s r), r/2 ≤ p.w := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have eq : (pads (lower s r) ++ pads (upper s r)).Perm (pads s) := by
    rw [← pads_append]
    exact (List.filter_append_perm (wide r) s).map Item.q
  rw [← area_perm eq,area_append] at t
  linarith only [t,side_area a]
end

variable {I A : Type} {c : Ctx I A} {s : I → Items} {l : I → Tiles} {r u b : I → ℝ}

theorem Has.stripSorted (scale : Scale c) (x : Has c s) (z : Has c r) (y : Has c b)
    (hr : ∀ i, 0 < r i) (hu : ∀ i, r i ≤ u i) (len : ∀ i, (s i).length ≤ (c.g i).n)
    (o : ∀ i, Desc Tile.h (pads (s i)))
    (h : ∀ i, ∀ p ∈ pads (s i), p.h ≤ p.w ∧ p.w ≤ u i)
    (t : ∀ i, 2*Universal.area (pads (s i))+r i^2/8 ≤ b i*r i) :
    Has c fun i => (Alg.stripSorted (c.g i).m (c.g i).n (s i) (r i) (u i) (b i)
      (hr i) (hu i) (len i) (o i) (h i) (t i)).val.output.data := by
  have n := scale.size len
  let d := c.each r s
  have v := (d.input.fst.div d.two).le d.input.snd.q.w
  have a : Has c fun i => lower (s i) (r i) := z.filter x n (fun i => wide (r i)) v
  have g : Has c fun i => upper (s i) (r i) :=
    z.filter x n (fun i k => !wide (r i) k) v.neg
  have na : Size c fun i => lower (s i) (r i) := n.filter _
  have base := (a.toRaw na).stack (na.map _)
  have f := (a.toPads na).height (na.map _)
  have top := Has.thinStrip scale g z (y.sub f) hr
    (fun i => (List.length_filter_le _ _).trans (len i))
    (fun i => filter_order _ _ (o i)) (fun i => upper_h (r := r i) (h i))
    (fun i => upper_t (t i))
  have nt : Size c (fun i => raw (upper (s i) (r i))) :=
    (n.filter (fun i k => !wide (r i) k)).map _
  apply (base.above (top.asDraw nt) f).has.congr
  intro i
  exact (sorted_eq (hr i) (hu i) (len i) (o i) (h i) (t i)
    ((List.length_filter_le _ _).trans (len i)) (filter_order _ _ (o i))
      (upper_h (h i)) (upper_t (t i))).symm

theorem Has.sortHeights (x : Has c l) (f : ∀ i, Few (l i)) :
    Has c fun i => (Alg.bands (l i) ((l i).map Tile.h)).data := by
  have n : Size c l := (c.const limit).le f
  exact x.bands n (x.simple n Tile.h (c.each _ l).input.snd.h) limit
    fun i => (List.length_map _).trans_le (f i)

theorem replace_eq {l t : Tiles} {u v : ℝ} (a : Plan l u v) (e : bag l = bag t) :
    (a.congr e).output.data = a.output.data := rfl

theorem Has.exactStrip (scale : Scale c) (x : Has c l) (z : Has c r) (y : Has c b)
    (hr : ∀ i, 0 < r i) (hu : ∀ i, r i ≤ u i) (len : ∀ i, (l i).length ≤ (c.g i).n)
    (f : ∀ i, Few (l i)) (h : ∀ i, ∀ p ∈ l i, p.w ≤ p.h ∧ p.h ≤ u i)
    (t : ∀ i, 2*Universal.area (l i)+r i^2/8 ≤ b i*r i) :
    Has c fun i => (Alg.exactStrip (c.g i).m (c.g i).n (l i) (r i) (u i) (b i)
      (hr i) (hu i) (len i) (f i) (h i) (t i)).val.output.data := by
  let v (i : I) := Alg.bands (Universal.flat (l i)) ((Universal.flat (l i)).map Tile.h)
  have n := scale.size len
  have a : Has c fun i => (v i).data :=
    (x.flat n).sortHeights fun i => (List.length_map _).trans_le (f i)
  have m : Size c fun i => (v i).data := n.flat.bands _
  simp only [Alg.exactStrip,replace_eq]
  refine Has.stripSorted scale (a.pad m) z y hr hu ?_ ?_ ?_ ?_

theorem Has.roundStrip (scale : Scale c) (x : Has c l) (z : Has c u) (y : Has c b)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (hu : ∀ i, 0 < u i) (w : ∀ i, u i ≤ 1) (len : ∀ i, (l i).length ≤ (c.g i).n)
    (f : ∀ i, Universal.area (l i) ≤ 1)
    (h : ∀ i, ∀ p ∈ l i, p.w ≤ p.h ∧ p.h ≤ u i)
    (t : ∀ i, 2*(Universal.area (l i)+ε)+u i^2/8 ≤ b i*u i) :
    Has c fun i => (Alg.roundStrip (g i) (l i) (u i) (b i)
      (hu i) (w i) (len i) (f i) (h i) (t i)).val.output.data := by
  have n := scale.size len
  have p (i : I) (k) (hk : k ∈ Universal.flat (l i)) : k.w ≤ u i :=
    (h i _ (mem_flat.mp hk)).2
  have ok (i : I) (k) (hk : k ∈ Universal.flat (l i)) : Alg.Size (u i) true k :=
    ⟨(p i _ hk).trans (w i),(h i _ (mem_flat.mp hk)).1.trans (p i _ hk),
      fun _ => (h i _ (mem_flat.mp hk)).1⟩
  let v (i : I) := Alg.batch (g i) true (u i) (w i) (Universal.flat (l i)) (ok i)
  have a : Has c fun i => (v i).data :=
    (x.flat n).batch n.flat z (c.flag true) g w ok scale.b
  have m (i : I) : (Universal.flat (l i)).length ≤ (c.g i).n :=
    (List.length_map _).trans_le (len i)
  simp only [Alg.roundStrip,replace_eq]
  refine Has.stripSorted (u := u) scale a z y hu (fun _ => le_rfl)
    (fun i => (v i).length_eq.trans_le (m i)) (fun i => (v i).order)
    (fun i => (v i).thickness rfl (p i)) ?_

end Universal.RAM
