import Universal.Halves
import Universal.Turn

/-! # A linear search for a turn in the profile

Only values at breakpoints are tested. For the active list the integral
is a sum of positive parts; all discarded summands together are affine.
The level at the origin is computed just once and passed to the search. -/

noncomputable section
namespace Universal.Alg

def integral (P : Tiles) (L z : ℝ) := excess P (L-z) - z^2/2

/-- All breakpoints of the active list lie strictly between the endpoints.
Every breakpoint of the original list in this interval is still active. -/
structure Window (P : Tiles) (L c r : ℝ) where
  a : ℝ
  b : ℝ
  k : ℝ
  q : ℝ
  l : Tiles
  left : 0 ≤ a
  gap : a < b
  right : b ≤ c
  signA : r ≤ integral P L a
  signB : integral P L b ≤ r
  inside : ∀ t ∈ l, a < L-t.h ∧ L-t.h < b
  cover : ∀ t ∈ P, a < L-t.h → L-t.h < b → t ∈ l
  value : ∀ z, a ≤ z → z ≤ b →
    integral P L z = integral l L z + k*z + q

structure Interval (P : Tiles) (L c r : ℝ) where
  a : ℝ
  b : ℝ
  left : 0 ≤ a
  gap : a < b
  right : b ≤ c
  signA : r ≤ integral P L a
  signB : integral P L b ≤ r
  clear : ∀ t ∈ P, a < L-t.h → b ≤ L-t.h

structure Search (P : Tiles) (L c r : ℝ) (n : ℕ) extends Interval P L c r where
  work : ℕ
  bound : work ≤ 2600*n+1

variable {P : Tiles} {L c r : ℝ}

def initial (P : Tiles) (L c : ℝ) (hc : 0 < c) (h : integral P L c ≤ excess P L) :
    {s : Window P L c (excess P L) // s.l.length ≤ P.length} := by
  let v := parts P fun t => L-t.h ≤ 0
  let w := parts v.no fun t => L-t.h < c
  have perm := (w.perm.append_left v.yes).trans v.perm
  refine ⟨⟨0,c,width v.yes,area v.yes - width v.yes*L,w.yes,le_rfl,hc,le_rfl,
    by simp [integral],h,?_,?_,?_⟩,?_⟩
  · exact fun t ht => ⟨lt_of_not_ge (v.bad t (w.yes_mem _ ht)),w.good t ht⟩
  · intro t ht ha hb
    rcases List.mem_append.mp (perm.mem_iff.mpr ht) with hv|hw
    · exact (not_le.mpr ha (v.good _ hv)).elim
    exact (List.mem_append.mp hw).resolve_right fun hf => w.bad t hf hb
  · intro z hz hz'
    have ha := area_eq (l := v.yes) (z := L-z)
      (fun p hp => by linarith only [hz,v.good _ hp])
    have hb := excess_zero (l := w.no) (z := L-z)
      (fun p hp => by linarith only [hz',w.bad _ hp])
    rw [integral,integral,← excess_perm perm,excess_append,excess_append,hb]
    linarith only [ha]
  · have hl := perm.length_eq
    simp only [List.length_append] at hl
    change w.yes.length ≤ P.length
    omega

namespace Window

abbrev Split (s : Window P L c r) := Halves (fun t => L-t.h) s.l

def low (s : Window P L c r) (u : s.Split) (h : integral P L u.x ≤ r) :
    Window P L c r := by
  have hx : s.a < u.x ∧ u.x < s.b := by
    obtain ⟨p,hp,e⟩ := u.mem
    exact e ▸ s.inside p hp
  have all := u.all s.inside
  refine ⟨s.a,u.x,s.k,s.q,u.a,s.left,hx.1,hx.2.le.trans s.right,s.signA,h,?_,?_,?_⟩
  · exact fun t ht => ⟨(all.1 _ ht).1,u.lo _ ht⟩
  · intro t ht ha hb
    have hl := u.perm.mem_iff.mpr (s.cover t ht ha (hb.trans hx.2))
    simp only [List.mem_append] at hl
    rcases hl with (hh|he)|hg
    · exact hh
    · exact (ne_of_lt hb (u.eq _ he)).elim
    exact (not_lt.mpr hb.le (u.hi _ hg)).elim
  · intro z hz h'
    have he := excess_zero (l := u.e) (z := L-z)
      (fun p hp => by linarith only [h',u.eq _ hp])
    have hb := excess_zero (l := u.b) (z := L-z)
      (fun p hp => by linarith only [h',u.hi _ hp])
    rw [s.value z hz (h'.trans hx.2.le),integral,integral,← excess_perm u.perm,excess_append,
      excess_append,he,hb,add_zero,add_zero]

def high (s : Window P L c r) (u : s.Split) (h : r ≤ integral P L u.x) :
    Window P L c r := by
  have hx : s.a < u.x ∧ u.x < s.b := by
    obtain ⟨p,hp,e⟩ := u.mem
    exact e ▸ s.inside p hp
  have all := u.all s.inside
  let v := u.a ++ u.e
  refine ⟨u.x,s.b,s.k+width v,s.q+area v-width v*L,u.b,s.left.trans hx.1.le,hx.2,
    s.right,h,s.signB,?_,?_,?_⟩
  · exact fun t ht => ⟨u.hi _ ht,(all.2.2 _ ht).2⟩
  · intro t ht ha hb
    have hl := u.perm.mem_iff.mpr (s.cover t ht (hx.1.trans ha) hb)
    simp only [List.mem_append] at hl
    rcases hl with (hh|he)|hg
    · exact (not_lt.mpr ha.le (u.lo _ hh)).elim
    · exact (ne_of_gt ha (u.eq _ he)).elim
    exact hg
  · intro z hz h'
    have ha := area_eq (l := v) (z := L-z) (List.forall_mem_append.mpr
      ⟨fun p hp => by linarith only [hz,u.lo _ hp],fun p hp => by linarith only [hz,u.eq _ hp]⟩)
    rw [s.value z (hx.1.le.trans hz) h',integral,integral,← excess_perm u.perm,excess_append]
    unfold v at *
    linarith only [ha]

def step (s : Window P L c r)
    (next : ∀ t : Window P L c r, t.l.length < s.l.length → Search P L c r t.l.length) :
    Search P L c r s.l.length := by
  if h : 0 < s.l.length then
    let u := halves (fun t => L-t.h) s.l h
    have ha := u.left
    have hb := u.right
    have cost := u.time
    obtain ⟨hx,hy⟩ : s.a < u.x ∧ u.x < s.b := by
      obtain ⟨p,hp,e⟩ := u.mem
      exact e ▸ s.inside p hp
    have ev := s.value u.x hx.le hy.le
    if g : integral s.l L u.x + s.k*u.x + s.q ≤ r then
      let t := s.low u (ev.trans_le g)
      have ht : t.l.length = u.a.length := rfl
      let b := next t (by omega)
      exact ⟨b.toInterval,u.work+130*s.l.length+b.work,by have := b.bound; omega⟩
    else
      let t := s.high u (by linarith only [ev,g])
      have ht : t.l.length = u.b.length := rfl
      let b := next t (by omega)
      exact ⟨b.toInterval,u.work+130*s.l.length+b.work,by have := b.bound; omega⟩
  else
    refine ⟨⟨s.a,s.b,s.left,s.gap,s.right,s.signA,s.signB,?_⟩,1,by omega⟩
    intro t ht ha
    by_contra! hb
    exact h (List.length_pos_of_mem (s.cover _ ht ha hb))

def search (s : Window P L c r) : Search P L c r s.l.length :=
  s.step fun t _ => t.search
termination_by s.l.length

end Window
end Universal.Alg
