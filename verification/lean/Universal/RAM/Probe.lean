import Universal.RAM.Prepare

/-! # Expanding a grid lookup

A search state is two addresses and a counter. The table and the key
remain fixed. An iteration overwrites the state. In particular there
is no stack proportional to the total number of probes. -/

noncomputable section
namespace Universal.RAM
open Alg

/-- From (a,b,u) to the terminal address and counter. -/
inductive Probe (d : Array ℕ) (t : Array ℝ) (x : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | stop {a u : ℕ} : Probe d t x a a u a u
  | left {a b u i k r : ℕ} {v : ℝ} :
    a < b → d[b-a]? = some r → t[a+r]? = some v → x ≤ v →
    Probe d t x a (a+r) (u+1) i k → Probe d t x a b u i k
  | right {a b u i k r : ℕ} {v : ℝ} :
    a < b → d[b-a]? = some r → t[a+r]? = some v → v < x →
    Probe d t x (a+r+1) b (u+1) i k → Probe d t x a b u i k

theorem probe (d : ℕ) (t : Array ℝ) (ht : t.size = d)
    (x : ℝ) (a b u : ℕ) (ord : a ≤ b) (inside : b < t.size)
    (lo : ∀ j, j+1 = a → ∀ h : j < t.size, t[j] < x) (hi : x ≤ t[b]) :
    let s := (bisect t x a b u ord inside lo hi).val
    Probe (offsets d) t x a b u s.index s.probes := by
  rw [bisect.eq_def,bisectStep]
  split
  · rename_i e
    subst a
    exact .stop
  · rename_i e
    let m := a+(b-a)/2
    have hlo : a ≤ m := by unfold m;omega
    have hhi : m < b := by unfold m;omega
    have hmd : b-a < (offsets d).size := by rw [offsets_len];omega
    have read := Array.getElem?_eq_getElem hmd
    rw [offsets_get] at read
    have hm : m < t.size := hhi.trans inside
    dsimp only
    split
    · rename_i h
      refine .left (by omega) read (Array.getElem?_eq_getElem hm) h ?_
      exact probe d t ht x a m (u+1) hlo hm lo h
    · rename_i h
      refine .right (by omega) read (Array.getElem?_eq_getElem hm) (lt_of_not_ge h) ?_
      have step : ∀ j, j+1 = m+1 → ∀ p : j < t.size, t[j] < x := by
        intro j hj _
        subst_vars
        cases Nat.succ.inj hj
        exact lt_of_not_ge h
      exact probe d t ht x (m+1) b (u+1) hhi inside step hi
termination_by b-a
decreasing_by all_goals omega

/-- The last index counts just the in-place iterations. A direct
lookup has none. In that case the floor operand must be in range. -/
inductive Access (g : Config) (t : Tables) (x : ℝ) : (ℕ × ℝ) → ℕ → Prop where
  | arithmetic {i k : ℕ} {v : ℝ} :
    g.m = .arithmetic → Probe t.mid t.table x 0 (t.size-1) 0 i k →
    t.table[i]? = some v → Access g t x (i,v) k
  | enhanced {y v : ℝ} :
    g.m = .floor → y = 2000*t.length*x → 0 ≤ y → y ≤ 2000*(g.n:ℝ) →
    t.table[⌊y⌋₊]? = some v → Access g t x (⌊y⌋₊,v) 0

def prepared {n : ℕ} {m : Model} (t : Grid m n) : Tables :=
  ⟨n,slots m n,t.vals,offsets (slots m n)⟩

theorem prepared_grid (g : Config) (hn : 0 < g.n) :
    prepared (grid g.m g.n hn) = tables g := rfl

theorem seek_access {n : ℕ} (t : Grid .arithmetic n) (x : ℝ) (hx : 0 < x)
    (s : Seek t.vals x) (time : s.probes ≤ 18*rate .arithmetic n)
    (h : Probe (offsets (slots .arithmetic n)) t.vals x 0 (slots .arithmetic n-1) 0
      s.index s.probes) :
    let j := found t x hx s time
    Access (cfg .arithmetic n) (prepared t) x (j.i,j.val) j.probes :=
  Access.arithmetic rfl h (Array.getElem?_eq_getElem s.valid)

theorem geom_access {n : ℕ} (t : Grid .arithmetic n) (x : ℝ) (hx : 0 < x)
    (r : ℕ) (hr : r < t.vals.size) (hi : x ≤ t.vals[r]) (eq : r = slots .arithmetic n-1)
    (time : bits r ≤ 18*rate .arithmetic n) :
    let j := searchTable t x hx r hr hi time
    Access (cfg .arithmetic n) (prepared t) x (j.i,j.val) j.probes := by
  let p := bisect t.vals x 0 r 0 (Nat.zero_le _) hr (by simp) hi
  have h : p.val.probes ≤ 18*rate .arithmetic n :=
    p.property.trans (by rw [zero_add,Nat.sub_zero];exact time)
  have v : Probe (offsets (slots .arithmetic n)) t.vals x 0 r 0 p.val.index p.val.probes :=
    probe _ _ t.size _ _ _ _ (Nat.zero_le _) hr (by simp) hi
  exact seek_access t x hx p.val h (eq ▸ v)

theorem access (g : Config) (hn : 0 < g.n) (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) :
    let j := locate (grid g.m g.n hn) x hx hu
    Access g (tables g) x (j.i,j.val) j.probes := by
  rw [← prepared_grid g hn]
  obtain ⟨m,n⟩ := g
  cases m
  · simp only [locate,geometric]
    apply geom_access
    rfl
  · have f := floor_domain n hx hu
    let t := grid .floor n hn
    let j := locate t x hx hu
    have h : j.i < t.vals.size := by rw [t.size];exact j.valid
    exact Access.enhanced rfl rfl f.1 f.2 (Array.getElem?_eq_getElem h)

end Universal.RAM
