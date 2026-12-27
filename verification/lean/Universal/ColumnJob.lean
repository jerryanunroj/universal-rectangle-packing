import Universal.Stacks

/-! # Choosing the standing pieces for the right column -/

noncomputable section
namespace Universal.Alg

variable {P T R A B N a r l : Tiles} {S F : Tile} {d L : ℝ}

structure RangeCut (l : Tiles) (d L : ℝ) where
  a : Tiles
  r : Tiles
  perm : (a ++ r).Perm l
  min : d ≤ width a
  max : width a ≤ L

def pickWidth (h : ∀ p ∈ l, p.w ≤ L) (hd : 0 ≤ d) (hL : 2*d ≤ L)
    (hl : d ≤ width l) : RangeCut l d L := by
  let s := parts l fun p => d ≤ p.w
  match e : s.yes with
  | p :: t =>
    have he := s.perm
    have hv := s.good
    rw [e] at he hv
    have hx := hv p (by simp)
    have hy := h p (he.mem_iff.mp (by simp))
    exact ⟨[p],t ++ s.no,he,by simpa,by simpa⟩
  | [] =>
    have perm := s.perm
    rw [e,List.nil_append] at perm
    if g : d < width l then
      let k := hit l d hd g
      have hp : k.item ∈ l := by
        have e' := k.seq
        exact List.mem_iff_append.mpr ⟨_,_,e'⟩
      have le := lt_of_not_ge (s.bad _ (perm.mem_iff.mpr hp))
      refine ⟨k.pre ++ [k.item],k.post,?_,?_,?_⟩
      · simp only [List.append_assoc,List.singleton_append]
        exact List.Perm.of_eq k.seq.symm
      · simp only [width_append,width_cons,width_nil];linarith only [k.cross]
      · simp only [width_append,width_cons,width_nil];linarith only [k.fits,hL,le]
    else exact ⟨l,[],by simp,hl,by linarith⟩

structure Column (l : Tiles) (d L : ℝ) extends RangeCut l d L where
  low : ∀ p ∈ a, p.h ≤ L

def shorten (i : Long P S T F R d) (j : Pivot P S F L)
    (perm : (a ++ r).Perm P) (high : ∀ p ∈ a, Z F < p.h) :
    Column r (dist P) L := by
  have he := j.left
  rw [← block_perm perm,block_append,block_full (l := a)
    (fun p hp => j.high.trans_lt (high p hp))] at he
  let s := slice r L
  let x := s.a
  let y := s.b
  have p : (x ++ y).Perm r := s.perm
  have hy : ∀ t ∈ y, t.h ≤ L := s.low
  have hx : width x = block r L := s.width_eq
  have hw := width_perm perm
  rw [width_append,← width_perm p,width_append] at hw
  have h₁ : dist P ≤ width y := by unfold dist; linarith only [he,hw,hx]
  have h₂ : 2*dist P ≤ L := by linarith only [i.twice_dist,i.du,j.low]
  have tw : ∀ t ∈ y, t.w ≤ L := by
    -- For the standing row the short side must not exceed its long side.
    intro t ht
    have h₃ := i.ordered t (perm.mem_iff.mp (List.mem_append_right _
      (p.mem_iff.mp (List.mem_append_right _ ht))))
    exact h₃.trans (hy t ht)
  let k := pickWidth tw i.dx.le h₂ h₁
  have h₃ := (k.perm.append_left x).trans p
  exact ⟨⟨k.a,x ++ k.r,(List.perm_append_comm_assoc k.a x k.r).trans h₃,k.min,k.max⟩,
    fun t ht => hy _ (k.perm.mem_iff.mp (List.mem_append_left _ ht))⟩


end Universal.Alg
