import Universal.ColumnJob

/-! # Completing the long-base construction once there is room to slide

The measure of the marks is used only in proof terms. The cut,
the column, the two group assignments and the positions require
no integration and no representation of a marked set. -/

noncomputable section
namespace Universal.Alg

variable {P T R A B N : Tiles} {S F : Tile} {d L : ℝ}

def finish (model : Model) (n : ℕ) (i : Groups P S T F R d A B N)
    (j : Pivot P S F L) (g : Room P N F L)
    (half : Plan A (gap P/2) S.h) (whole : Plan B (gap P) S.h)
    (hP : P.length ≤ n) (hN : N.length ≤ n) (few : Few N) :
    Job model n 5 (Answer P S T) := by
  let c := W-L-Z F
  let t := span P N (Z F)
  have ht : 0 ≤ t := span_nn _ _ _
  have hl : 0 < L := S.hp.trans_le j.low
  have hz : 0 < Z F := S.hp.trans i.uh
  have hm : Z F < W-L := sub_pos.mp g.pos
  have cap : excess P (Z F) ≤ c^2/2 := by
    unfold c
    linarith only [g.cap,sq_nonneg (span P N (Z F))]
  let u := turn P (W-L) (Z F) hm cap
  let U := u.a
  let V := u.b
  have perm : (U ++ V).Perm P := u.perm
  have cut : width U < c := u.room
  have triangle : (c^2-(c-width U)^2)/2 ≤ excess U (Z F) := u.triangle
  have across : ∀ p ∈ V, p.h ≤ W-L-width U := u.low
  let v := shorten i.toLong j perm u.tall
  let C := v.a
  let M := v.r
  have p : (C ++ M).Perm V := v.perm
  have short : ∀ t ∈ C, t.h ≤ L := v.low
  have low : dist P ≤ width C := v.min
  have hh : width C ≤ L := v.max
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
  have h₂ : 0 ≤ Z F-width C := sub_nonneg.mpr (hh.trans j.high)
  have total : 2*gap P ≤ (H-width M) + (Z F-width C) := by
    rw [gap_dist]
    have h : 2*Δ < H/2 := by unfold Δ; linarith only [Hlo,Whi]
    have h' := i.dx
    unfold dist at h' ⊢
    linarith only [sum,width_nn U,h,h',i.zhalf]
  have gA := half.swap.mono j.low le_rfl
  have gB := whole.swap.mono j.low le_rfl
  let g' := allocate i.gn gA gB total
  have geq := g'.eq
  have len₁ := perm.length_eq
  have len₂ := p.length_eq
  rw [List.length_append] at len₁ len₂
  let mid := opposing model n M N (Z F) a L sub slide_space ub left mw mh g'.low
    (by linarith only [j.high,ha]) few hN (by omega)
  have wall := Plan.row (le_refl (width U))
    (fun m h => i.hbound .long m (perm.mem_iff.mp (List.mem_append_left _ h)))
  have pack := wall.side mid.val (width_nn U) (add_nonneg hz.le ha.le)
    (by unfold a c; linarith : width U + (Z F+a) ≤ W-L)
  have first : Plan [F] L F.w := (Plan.one (p := F) le_rfl (i.wu'.trans j.low)).swap
  have col := (turned short le_rfl).above g'.high (width_nn C) h₂
    (by linarith : width C + (Z F-width C) ≤ Z F)
  have right := first.above col F.wn hz.le (by unfold Z; linarith : F.w + Z F ≤ H)
  refine ⟨(pack.side right (hz.le.trans hm.le) hl.le
    (by linarith : W-L + L ≤ W)).congr ?_,((u.bill hP).plus mid.bill).plus (.scans model n 100)⟩
  rw [bag_append (l := P),← bag_perm perm,← bag_perm i.perm]
  rw [bag_append (l := U) (k := V), ← bag_perm p,bag_cons (p := F) (l := R),← bag_perm i.parts]
  rw [bag_append] at geq
  simp only [bag_append,bag_cons,bag_nil,add_zero] at geq ⊢
  rw [← geq]
  ac_rfl


end Universal.Alg
