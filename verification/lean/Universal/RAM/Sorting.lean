import Universal.RAM.Draw

/-! # Sorting by a bounded set of cuts, and rounding arbitrary lists -/

noncomputable section
namespace Universal.RAM
open Alg

variable {I A : Type} {c : Ctx I A} {l : I → Tiles} {z : I → List ℝ}

def bandKey (s : List ℝ) (p : Tile) : Fin (s.length+1) :=
  ⟨below s p.h,Nat.lt_succ_of_le (below_le _ _)⟩

theorem Has.bands (h : Has c l) (n : Size c l) (u : Has c z)
    (k : ℕ) (b : ∀ i, (z i).length ≤ k) :
    Has c fun i => (Alg.bands (l i) (z i)).data := by
  let d := c.each z l
  have e : Size d (fun i => z i.1.1) := (d.const k).le fun i => b _
  let v := (d.each (fun i => i.1.2.h) (fun i => z i.1.1)).input
  have a := d.input.snd.h.filter d.input.fst e
    (fun i y => decide (y < i.1.2.h)) (v.snd.lt v.fst)
  have t := u.map h n (fun i p => ((bandKey (z i) p).val,p)) (a.len.pair d.input.snd)
  have w : Size c z := (c.const k).le b
  have r := Has.sort (s := l) (fun i => bandKey (z i)) (fun _ => id)
    (u.len.nadd (c.nat 1)) t w.len.inc n
  exact r.congr fun i => List.map_id _

theorem bands_len (l : Tiles) (z : List ℝ) : (bands l z).data.length = l.length :=
  (bands l z).perm.length_eq

theorem Size.bands (n : Size c l) (z : I → List ℝ) :
    Size c fun i => (Alg.bands (l i) (z i)).data := n.le fun _ => (bands_len ..).le

theorem tierSorted_eq (s : Items) (o : Desc Tile.h (pads s)) (v : ∀ p ∈ raw s, p.h ≤ 1) :
    (tierSorted s o v).data = positions s 0 0 :=
  ranked_data _ _ (fun _ => True) (List.Pairwise.imp (fun h _ _ ht => ht.trans_le h) o)

theorem tierBands_eq {D : ℝ} (t : List ℝ) (s : Tiles) (v : ∀ p ∈ s, p.h ≤ D) :
    (tierBands t s v).data = row (bands s t).data :=
  ranked_data _ _ (· ∈ t) (by rw [pads_unchanged]; exact (bands s t).order)

theorem sortedRow_eq {s : Tiles} (a : Bands s (s.map Tile.h)) :
    (sortedRow a).data = row a.data :=
  ranked_data _ _ (fun _ => True) (by rw [pads_unchanged]
                                      exact List.Pairwise.imp (fun h _ _ ht => ht.trans_le h) a.exact)

section Tags
variable {m : Model} {n : ℕ} {w : Bool} {b : ℝ}

def entry (g : Grid m n) (w : Bool) (b : ℝ) (e : b ≤ 1) (p : Tile) : ℕ × Item :=
  if h : p.w ≤ 1 ∧ p.h ≤ b ∧ (w = true → p.h ≤ p.w) then
    let u := (tag g w b e p h).val
    (u.id.val,u.item)
  else (0,unchanged p)

theorem entry_list (g : Grid m n) (e : b ≤ 1) (s : Tiles)
    (h : ∀ p ∈ s, Alg.Size b w p) :
    s.map (entry g w b e) =
      (markList g w b e s h).val.map fun i => (i.id.val,i.item) := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have hh := List.forall_mem_cons.mp h
    change _ = ((tag g w b e p hh.1).val.id.val,(tag g w b e p hh.1).val.item) ::
      ((markList g w b e s hh.2).val.map fun i => (i.id.val,i.item))
    erw [List.map_cons,entry,dite_eq_left hh.1,ih hh.2]

theorem batch_scatter (g : Grid m n) (e : b ≤ 1) (s : Tiles)
    (h : ∀ p ∈ s, Alg.Size b w p) :
    scatter (slots m n) (s.map (entry g w b e)) = (batch g w b e s h).data := by
  rw [entry_list g e s h]
  exact scatter_sort Tag.id Tag.item _

end Tags

theorem Has.entry {p : I → Tile} {b : I → ℝ} {w : I → Bool}
    (a : Has c p) (u : Has c b) (v : Has c w) (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (e : ∀ i, b i ≤ 1) (h : ∀ i, Alg.Size (b i) (w i) (p i)) :
    Has c fun i => RAM.entry (g i) (w i) (b i) (e i) (p i) := by
  have t := a.h.lookup g (fun i => (p i).hp) (fun i => (h i).2.1.trans (e i))
  let j := fun i => (Alg.tag (g i) (w i) (b i) (e i) (p i) (h i)).val
  have y := u.min t.snd
  have x := v.choose (a.w.max y) a.w
  have r : Has c (fun i => (j i).item.q) := Has.make x y a.label
  have q : Has c (fun i => (j i).item) := Has.item a r
  apply (t.fst.pair q).congr
  intro i
  erw [RAM.entry,dite_eq_left (h i)]
  rfl

theorem Has.batch {b : I → ℝ} {w : I → Bool}
    (a : Has c l) (n : Size c l) (u : Has c b) (v : Has c w)
    (g : ∀ i, Grid (c.g i).m (c.g i).n)
    (e : ∀ i, b i ≤ 1) (h : ∀ i, ∀ p ∈ l i, Alg.Size (b i) (w i) p)
    (nb : Bound c (fun i => (c.g i).n)) :
    Has c fun i => (Alg.batch (g i) (w i) (b i) (e i) (l i) (h i)).data := by
  let d := c.each (fun i => (b i,w i)) l
  let f := fun i => RAM.entry (g i) (w i) (b i) (e i)
  have p := d.input.snd.entry d.input.fst.fst d.input.fst.snd
    (fun i => g i.1.1) (fun i => e i.1.1) (fun i => h i.1.1 _ i.2)
  have r := (u.pair v).map a n f p
  have q := (nb.inc.mul 120000).le (h := fun i => slots (c.g i).m (c.g i).n)
    fun i => slots_bound _ _
  have t := (c.slots.pair r).follow .sort ((q.add (n.map f).len).mul 5).inc
    (y := fun i => scatter (slots (c.g i).m (c.g i).n) ((l i).map (f i))) (fun _ => .sort _ _)
  exact t.congr fun i => batch_scatter _ _ _ (h i)

end Universal.RAM
