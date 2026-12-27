import Universal.Buckets
import Universal.Canvas
import Universal.Row

/-! # Ordering by a bounded set of horizontal cuts

Count the cut heights strictly below a piece and use that count
as its bucket index. Every requested profile is then exact, even
though the order within each band is arbitrary. -/

noncomputable section
namespace Universal.Alg

def below (z : List ℝ) (h : ℝ) := (z.filter (fun x => decide (x < h))).length

theorem below_le (z : List ℝ) (h : ℝ) : below z h ≤ z.length := List.length_filter_le _ _

theorem below_mono (z : List ℝ) {a b : ℝ} (h : a ≤ b) : below z a ≤ below z b := by
  induction z with
  | nil => exact le_rfl
  | cons x z ih =>
    by_cases h₁ : x < a
    · simpa [below,h₁,h₁.trans_le h] using ih
    by_cases h₂ : x < b <;> simp [below,h₁,h₂] at * <;> omega

theorem below_strict {z : List ℝ} {a b t : ℝ} (ht : t ∈ z) (h : a ≤ t) (h' : t < b) :
    below z a < below z b := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ht
  have hl := below_mono l (h.trans h'.le)
  have hr := below_mono r (h.trans h'.le)
  simp [below,not_lt.mpr h,h'] at *
  omega

def Across (z : List ℝ) (a b : Tile) := ∀ t ∈ z, t < b.h → t < a.h

structure Bands (l : Tiles) (z : List ℝ) where
  data : Tiles
  perm : data.Perm l
  order : data.Pairwise (Across z)
  work : ℕ
  bound : work ≤ 100*(l.length+1)*(z.length+1)

def bands (l : Tiles) (z : List ℝ) : Bands l z := by
  let key := fun p : Tile => (⟨below z p.h,Nat.lt_succ_of_le (below_le z p.h)⟩ : Fin (z.length+1))
  let t := bucketSort key l
  refine ⟨t.data,t.perm,?_,l.length*(z.length+1)+t.visits,?_⟩
  · apply t.order.imp
    intro a b h x hx lt
    by_contra! ha
    exact not_le.mpr (below_strict hx ha lt) h
  · have := t.bound
    nlinarith only [this, Nat.zero_le (l.length*z.length),Nat.zero_le l.length,Nat.zero_le z.length]

theorem Bands.exact {l : Tiles} (d : Bands l (l.map Tile.h)) : Desc Tile.h d.data := by
  apply List.pairwise_of_forall_sublist
  intro a b ab
  have h : Across (l.map Tile.h) a b := (List.pairwise_cons.mp (d.order.sublist ab)).1 b (by simp)
  have h' : a ∈ l := d.perm.mem_iff.mp (ab.subset (by simp))
  by_contra! h₁
  exact not_lt.mpr le_rfl (h a.h (List.mem_map_of_mem h') h₁)

def Tier (l : Tiles) (D : ℝ) (test : ℝ → Prop) (z : Place) :=
  0 ≤ z.x ∧ z.y = 0 ∧ z.x + z.w ≤ width l ∧
  z.h ≤ D ∧ ∀ t, test t → t < z.h → z.x + z.w ≤ block l t

def LineZone (s : Items) (x : ℝ) (test : ℝ → Prop) (z : Place) :=
  x ≤ z.x ∧ z.y = 0 ∧ z.x + z.w ≤ x+width (pads s) ∧
  z.toTile ∈ raw s ∧ ∀ t, test t → t < z.h → z.x + z.w ≤ x+block (pads s) t

def rankedLine (s : Items) (x : ℝ) (test : ℝ → Prop)
    (ord : (pads s).Pairwise fun a b => ∀ t, test t → t < b.h → t < a.h) :
    Canvas (raw s) (LineZone s x test) := by
  match s with
  | [] => exact .nil
  | i :: s =>
    have h := List.pairwise_cons.mp ord
    let a := Canvas.one (R := fun z => z = (⟨i.p,x,0⟩ : Place)) ⟨i.p,x,0⟩ rfl
    let b := rankedLine s (x+i.q.w) test h.2
    refine Canvas.join a b ?_ ?_ ?_
    · rintro p q rfl hq
      exact .inl ((add_le_add_right i.wide _).trans hq.1)
    · rintro p rfl
      simp only [LineZone,pads_cons,width_cons,raw_cons,block_cons]
      refine ⟨le_rfl,trivial,by linarith only [i.wide,width_nn (pads s)],by simp,fun t _ ht => ?_⟩
      rw [ite_eq_left (ht.trans_le i.high)]
      linarith only [i.wide,block_nn (pads s) t]
    · rintro p ⟨hx,hy,hw,hp,ht⟩
      simp only [LineZone,pads_cons,width_cons,raw_cons]
      refine ⟨(le_add_of_nonneg_right i.q.wn).trans hx,hy,by linarith only [hw],
        .tail _ hp,fun t test' small => ?_⟩
      obtain ⟨j,hj,e⟩ := List.mem_map.mp hp
      have hh := h.1 j.q (List.mem_map_of_mem hj) t test'
        (by rw [← show j.p.h = p.h from congrArg Tile.h e] at small; exact small.trans_le j.high)
      rw [block_cons,ite_eq_left hh]
      linarith only [ht t test' small]

variable {l : Tiles}

def tierSorted (s : Items) (o : Desc Tile.h (pads s)) (v : ∀ p ∈ raw s, p.h ≤ 1) :
    Canvas (raw s) (Tier (pads s) 1 (fun _ => True)) := by
  let b := rankedLine s 0 (fun _ => True) (List.Pairwise.imp
    (fun h _ _ ht => ht.trans_le h) o)
  apply b.mono
  rintro p ⟨hx,hy,hw,hp,ht⟩
  simp only [zero_add] at hw ht
  exact ⟨hx,hy,hw,v _ hp,ht⟩

def tierBands {D : ℝ} (t : List ℝ) (l : Tiles) (v : ∀ p ∈ l, p.h ≤ D) :
    Canvas l (Tier l D (· ∈ t)) := by
  let a := bands l t
  let s := a.data.map unchanged
  let b := rankedLine s 0 (· ∈ t) (by rw [show pads s = a.data from pads_unchanged _];exact a.order)
  have perm : (raw s).Perm l := by rw [show raw s = a.data from raw_unchanged _];exact a.perm
  have aux : (pads s).Perm l := by rw [show pads s = a.data from pads_unchanged _];exact a.perm
  apply (b.perm perm).mono
  rintro p ⟨hx,hy,hw,hp,ht⟩
  simp only [zero_add,width_perm aux,block_perm aux] at hw ht
  exact ⟨hx,hy,hw,v _ (perm.mem_iff.mp hp),ht⟩

def sortedRow (a : Bands l (l.map Tile.h)) : Canvas l (Row l) := by
  let s := a.data.map unchanged
  have perm : (raw s).Perm l := by rw [show raw s = a.data from raw_unchanged _];exact a.perm
  have aux : (pads s).Perm l := by rw [show pads s = a.data from pads_unchanged _];exact a.perm
  have o : Desc Tile.h (pads s) := by rw [show pads s = a.data from pads_unchanged _];exact a.exact
  let b := rankedLine s 0 (fun _ => True) (List.Pairwise.imp
    (fun h _ _ ht => ht.trans_le h) o)
  apply (b.perm perm).mono
  rintro p ⟨hx,hy,hw,hp,ht⟩
  simp only [zero_add,width_perm aux,block_perm aux] at hw ht
  exact ⟨hx,hy,hw,perm.mem_iff.mp hp,fun t => ht t trivial⟩

end Universal.Alg
