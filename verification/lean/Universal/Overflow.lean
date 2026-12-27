import Universal.Halves

/-! # Width selection in an unsorted list -/

noncomputable section
namespace Universal.Alg

structure Hit (l : Tiles) (c : ℝ) where
  pre : Tiles
  item : Tile
  post : Tiles
  seq : l = pre ++ item :: post
  fits : width pre ≤ c
  cross : c < width pre + item.w

def hit (l : Tiles) (c : ℝ) (hc : 0 ≤ c) (h : c < width l) : Hit l c := by
  match l with
  | [] => simp at h; linarith
  | p :: l =>
    if t : c < p.w then exact ⟨[],p,l,rfl,hc,by simpa⟩
    else
      let r := hit l (c-p.w) (by linarith) (by rw [width_cons] at h; linarith)
      refine ⟨p :: r.pre,r.item,r.post,congrArg (List.cons p) r.seq,?_,?_⟩
      · rw [width_cons]; linarith only [r.fits]
      · rw [width_cons]; linarith only [r.cross]

structure Cut (l : Tiles) (c : ℝ) where
  pre : Tiles
  item : Tile
  post : Tiles
  perm : (pre ++ item :: post).Perm l
  fits : width pre ≤ c
  cross : c < width pre + item.w
  tall : ∀ p ∈ pre, item.h ≤ p.h
  short : ∀ p ∈ post, p.h ≤ item.h
  work : ℕ
  bound : work ≤ 2500*l.length

variable {l : Tiles} {c : ℝ}

theorem Cut.mem (r : Cut l c) : r.item ∈ l :=
  r.perm.mem_iff.mp (List.mem_append_right _ (by simp))

def cutStep (l : Tiles) (c : ℝ) (hc : 0 ≤ c) (h : c < width l)
    (next : ∀ a : Tiles, a.length < l.length → ∀ z : ℝ, 0 ≤ z → z < width a → Cut a z) :
    Cut l c := by
  have hl : 0 < l.length := by
    by_contra! z
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z),width_nil] at h
    linarith
  let m := halves (fun p => -p.h) l hl
  have ha : ∀ t ∈ m.a, -m.x < t.h := fun t ht => by linarith only [m.lo t ht]
  have he : ∀ t ∈ m.e, t.h = -m.x := fun t ht => by linarith only [m.eq t ht]
  have hb : ∀ t ∈ m.b, t.h < -m.x := fun t ht => by linarith only [m.hi t ht]
  have la := m.left
  have lb := m.right
  have time := m.time
  if h₁ : c < width m.a then
    let r := next m.a (by omega) c hc h₁
    have t := ha _ r.mem
    refine ⟨r.pre,r.item,r.post ++ m.e ++ m.b,?_,r.fits,r.cross,r.tall,?_,
      m.work+120*l.length+r.work,by have := r.bound; omega⟩
    · have perm := ((r.perm.append_right m.e).append_right m.b).trans m.perm
      simpa only [List.append_assoc,List.cons_append] using perm
    · simp only [List.forall_mem_append]
      exact ⟨⟨r.short,fun p hp => (he p hp).le.trans t.le⟩,fun p hp => (hb p hp).le.trans t.le⟩
  else if h₂ : c < width m.a + width m.e then
    let r := hit m.e (c-width m.a) (by linarith) (by linarith)
    have hm : ∀ t ∈ r.pre ++ r.item :: r.post, t.h = -m.x := r.seq ▸ he
    simp only [List.forall_mem_append,List.forall_mem_cons] at hm
    refine ⟨m.a ++ r.pre,r.item,r.post ++ m.b,?_,?_,?_,?_,?_,
      m.work+120*l.length,by omega⟩
    · have perm := m.perm
      rw [r.seq] at perm
      simpa only [List.append_assoc,List.cons_append] using perm
    · rw [width_append]; linarith only [r.fits]
    · rw [width_append]; linarith only [r.cross]
    · rw [hm.2.1]
      exact List.forall_mem_append.mpr ⟨fun p hp => (ha p hp).le,fun p hp => (hm.1 p hp).ge⟩
    · rw [hm.2.1]
      exact List.forall_mem_append.mpr ⟨fun p hp => (hm.2.2 p hp).le,fun p hp => (hb p hp).le⟩
  else
    have h₃ : c - width (m.a ++ m.e) < width m.b := by
      rw [← width_perm m.perm,width_append] at h
      linarith
    let r := next m.b (by omega) (c-width (m.a ++ m.e)) (by rw [width_append]; linarith) h₃
    have t := hb _ r.mem
    refine ⟨m.a ++ m.e ++ r.pre,r.item,r.post,?_,?_,?_,?_,r.short,
      m.work+120*l.length+r.work,by have := r.bound; omega⟩
    · rw [List.append_assoc]
      exact (r.perm.append_left _).trans m.perm
    · rw [width_append]; linarith only [r.fits]
    · rw [width_append]; linarith only [r.cross]
    · simp only [List.forall_mem_append]
      exact ⟨⟨fun p hp => (t.trans (ha p hp)).le,fun p hp => t.le.trans (he p hp).ge⟩,r.tall⟩

def cut (l : Tiles) (c : ℝ) (hc : 0 ≤ c) (h : c < width l) : Cut l c :=
  cutStep l c hc h (fun a _ z hz ha => cut a z hz ha)
termination_by l.length

end Universal.Alg
