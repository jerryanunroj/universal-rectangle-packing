import Universal.Compare

/-! # Choosing pieces for the right column and completing the packing -/

noncomputable section
namespace Universal

variable {P T R A B N a r l : Tiles} {S F : Tile} {d L : ℝ}

theorem pick_width (h : ∀ p ∈ l, p.w ≤ L) (hd : 0 ≤ d) (hL : 2*d ≤ L)
    (hl : d ≤ width l) :
    ∃ a r : Tiles, (a ++ r).Perm l ∧ d ≤ width a ∧ width a ≤ L := by
  by_cases one : ∃ p ∈ l, d ≤ p.w
  · obtain ⟨p,hp,hp'⟩ := one
    have hh := h p hp
    obtain ⟨a,r,rfl⟩ := List.mem_iff_append.mp hp
    exact ⟨[p],a ++ r,(List.perm_middle (a := p) (l₁ := a) (l₂ := r)).symm,by simpa using And.intro hp' hh⟩
  push Not at one
  rcases hl.eq_or_lt with ht|ht
  · exact ⟨l,[],by simp,ht.le,by linarith only [hL,ht,hd]⟩
  obtain ⟨a,p,r,rfl,ha,hp⟩ := cross_width l hd ht
  have h₁ := one p (by simp)
  exact ⟨a ++ [p],r,by simp,by simp; linarith only [hp],
    by simp; linarith only [h₁,ha,hL]⟩

theorem Long.shorten (i : Long P S T F R d) (j : Pivot P S F L)
    (perm : (a ++ r).Perm P) (high : ∀ p ∈ a, Z F < p.h) :
    ∃ C M : Tiles, (C ++ M).Perm r ∧ (∀ p ∈ C, p.h ≤ L) ∧
      dist P ≤ width C ∧ width C ≤ L := by
  have he := j.left
  rw [← block_perm perm,block_append,block_full (l := a)
    (fun p hp => j.high.trans_lt (high p hp))] at he
  obtain ⟨x,y,p,_,hy,hx,_⟩ := cut_height r L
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
  obtain ⟨C,M,sub,low,hig⟩ := pick_width tw i.dx.le h₂ h₁
  have h₃ := (sub.append_left x).trans p
  exact ⟨C,x ++ M,(List.perm_append_comm_assoc C x M).trans h₃,
    fun t ht => hy _ (sub.mem_iff.mp (List.mem_append_left _ ht)),low,hig⟩

theorem Groups.placement (i : Groups P S T F R d A B N) (j : Pivot P S F L)
    (g : Room P N F L) : Fits (P ++ S :: T) W H := by
  let c := W-L-Z F
  let t := span P N (Z F)
  have ht : 0 ≤ t := span_nn _ _ _
  have hl : 0 < L := S.hp.trans_le j.low
  have hz : 0 < Z F := S.hp.trans i.uh
  have hm : Z F < W-L := sub_pos.mp g.pos
  have cap : excess P (Z F) ≤ c^2/2 := by
    unfold c
    linarith only [g.cap,sq_nonneg (span P N (Z F))]
  obtain ⟨U,V,perm,cut,high,across,triangle⟩ := turn_cut hm cap
  obtain ⟨C,M,p,short,low,hh⟩ := i.shorten j perm high
  let a := c-width U
  have ha : 0 < a := sub_pos.mpr cut
  have price : t^2 ≤ a^2/2 := by
    have eq := excess_perm perm (Z F)
    rw [excess_append] at eq
    unfold t a c
    linarith only [triangle,g.cap,eq,excess_nn V (Z F)]
  have slide_space : t < a := by nlinarith only [price,ht,ha]
  have mw : ∀ p ∈ M, p.h ≤ Z F+a := by
    intro m h
    have hv := across m (p.mem_iff.mp (List.mem_append_right _ h))
    unfold a c
    linarith only [hv]
  have sum := width_perm perm
  rw [width_append,← width_perm p,width_append] at sum
  have mh : width M ≤ H := by
    unfold dist at low
    linarith only [sum,low,width_nn U]
  have sub : ∀ x, block M x ≤ block P x := by
    intro x
    rw [← block_perm perm,block_append,← block_perm p,block_append]
    linarith only [block_nn U x,block_nn C x]
  have ub : ∀ m ∈ N, t < m.w ∧ m.w ≤ Z F := by
    intro m h
    have hb := i.sizes m h
    exact ⟨g.short.trans hb.1,hb.2.1.trans (hb.2.2.trans i.uh.le)⟩
  have left : ∀ m ∈ N, L+m.w ≤ Z F+a := by
    intro m h
    have eq : m.w ≤ Z F-L+t := i.free j m h
    linarith only [slide_space,eq]
  have ceiling := slide sub slide_space ub left
  have h₂ : 0 ≤ Z F-width C := sub_nonneg.mpr (hh.trans j.high)
  have total : 2*gap P ≤ (H-width M) + (Z F-width C) := by
    rw [gap_dist]
    have h : 2*Δ < H/2 := by unfold Δ; linarith only [Hlo,Whi]
    have h' := i.dx
    unfold dist at h' ⊢
    linarith only [sum,width_nn U,h,h',i.zhalf]
  have gA := i.half.swap.mono j.low le_rfl
  have gB := i.whole.swap.mono j.low le_rfl
  obtain ⟨G₁,G₂,geq,hG₁,hG₂⟩ := two_gaps i.gn gA gB total
  have mid := oppose (bottom mw mh) ceiling hG₁ (by linarith only [j.high,ha])
  have wall := Fits.row (le_refl (width U))
    (fun m h => i.hbound .long m (perm.mem_iff.mp (List.mem_append_left _ h)))
  have pack := wall.side mid (width_nn U) (add_nonneg hz.le ha.le)
    (by unfold a c; linarith : width U + (Z F+a) ≤ W-L)
  have first : Fits [F] L F.w := (Fits.one (p := F) le_rfl (i.wu'.trans j.low)).swap
  have col := (turned_stack short le_rfl).above hG₂ (width_nn C) h₂
    (by linarith : width C + (Z F-width C) ≤ Z F)
  have right := first.above col F.wn hz.le (by unfold Z; linarith : F.w + Z F ≤ H)
  apply Fits.congr (pack.side right (hz.le.trans hm.le) hl.le (by linarith))
  rw [bag_append (l := P),← bag_perm perm,← bag_perm i.perm]
  rw [bag_append (l := U) (k := V), ← bag_perm p,bag_cons (p := F) (l := R),← bag_perm i.parts]
  rw [bag_append] at geq
  simp only [bag_append,bag_cons,bag_nil,add_zero] at geq ⊢
  rw [← geq]
  ac_rfl

end Universal
