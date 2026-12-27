import Universal.Cuts
import Universal.Shelves

/-! # Querying the staircase at descending heights

An ordered cursor consumes each standing piece at most once.
The unordered version rescans the row but is used only when the
number of queries is bounded independently of the input. -/

noncomputable section
namespace Universal.Alg

variable {P : Tiles} {z D : ℝ} {slow : Bool}

structure Scan (P : Tiles) (z : ℝ) where
  val : ℝ
  rest : Tiles
  hit : val = block P z
  sorted : Desc Tile.h rest
  future : ∀ y, y ≤ z → block P y = val + block rest y
  visits : ℕ
  count : visits + rest.length ≤ P.length+1

def scan (P : Tiles) (z : ℝ) (o : Desc Tile.h P) : Scan P z := by
  match P with
  | [] => exact ⟨0,[],rfl,.nil,by simp,1,by simp⟩
  | p :: l =>
    have ord := List.pairwise_cons.mp o
    if h : z < p.h then
      let t := scan l z ord.2
      refine ⟨p.w+t.val,t.rest,?_,t.sorted,?_,1+t.visits,?_⟩
      · rw [block_cons,ite_eq_left h,t.hit]
      · intro y hy
        rw [block_cons,ite_eq_left (hy.trans_lt h),t.future y hy,add_assoc]
      · rw [List.length_cons];have := t.count;omega
    else
      have hh := le_of_not_gt h
      have g : ∀ q ∈ p :: l, q.h ≤ z :=
        List.forall_mem_cons.mpr ⟨hh,fun q hq => (ord.1 _ hq).trans hh⟩
      exact ⟨0,p :: l,(block_zero g).symm,o,by simp,1,by omega⟩

structure Cursor (P : Tiles) (slow : Bool) (D : ℝ) where
  rest : Tiles
  x : ℝ
  sorted : slow = false → Desc Tile.h rest
  future : ∀ z, z ≤ D → block P z = x + block rest z

def extra (P : Tiles) (slow : Bool) := if slow then P.length else 0

structure Query (a : Cursor P slow D) (z : ℝ) where
  val : ℝ
  next : Cursor P slow z
  hit : val = block P z
  visits : ℕ
  count : visits + next.rest.length ≤ a.rest.length+1+extra P slow

def Cursor.get (a : Cursor P slow D) (z : ℝ) (hz : z ≤ D) : Query a z := by
  if h : slow then
    exact ⟨block P z,⟨a.rest,a.x,a.sorted,fun _ hy => a.future _ (hy.trans hz)⟩,rfl,
      P.length,by simp only [extra,h,ite_true];omega⟩
  else
    let q := scan a.rest z (a.sorted (by simpa using h))
    refine ⟨a.x+q.val,⟨q.rest,a.x+q.val,fun _ => q.sorted,?_⟩,?_,q.visits,?_⟩
    · intro y hy
      rw [a.future y (hy.trans hz),q.future _ hy,add_assoc]
    · rw [a.future z hz,q.hit]
    · exact q.count.trans (Nat.le_add_right _ _)

def Cursor.start (P : Tiles) (slow : Bool) (D : ℝ) (h : slow = false → Desc Tile.h P) :
    Cursor P slow D := ⟨P,0,h,by simp⟩

/-- Consume a maximal consecutive run. The residual list is shared;
its width is never computed to decide whether to stop. -/
structure Run (s : Items) (c : ℝ) where
  head : Items
  rest : Items
  eq : s = head ++ rest
  fits : width (pads head) ≤ c
  next : ∀ i t, rest = i :: t → c < width (pads head) + i.q.w
  visits : ℕ
  bound : visits ≤ head.length+1

def run (s : Items) (c : ℝ) (hc : 0 ≤ c) : Run s c := by
  match s with
  | [] => exact ⟨[],[],rfl,hc,by simp,1,by simp⟩
  | i :: s =>
    if h : i.q.w ≤ c then
      let r := run s (c-i.q.w) (sub_nonneg.mpr h)
      refine ⟨i :: r.head,r.rest,congrArg (List.cons i) r.eq,?_,?_,1+r.visits,?_⟩
      · rw [pads_cons,width_cons];linarith only [r.fits]
      · intro j t hj
        rw [pads_cons,width_cons];linarith only [r.next _ _ hj]
      · rw [List.length_cons]; have := r.bound;omega
    else
      refine ⟨[],i :: s,rfl,hc,?_,1,by simp⟩
      rintro _ _ e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      simpa using lt_of_not_ge h

end Universal.Alg
