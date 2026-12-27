import Universal.ShortJob
import Universal.LongJob

/-! # The finite algorithm

Products and comparisons in the control flow use the squared area
targets directly. W and H are the two fixed real constants. -/

noncomputable section
namespace Universal.Alg

variable {P T l : Tiles} {S F : Tile} {M : Model} {n : ℕ}

def startPack (g : Grid M n) (i : Start P S T) (len : (P ++ S :: T).length ≤ n) :
    Job M n 29 (Answer P S T) := by
  let f := top Tile.w (S :: T) (by simp)
  let cost := Bill.scans M n 20
  have sm (B : ℝ) : Small (B-width P) S.h [] := by simp [Small]
  if h : width P ≤ H then
    have j : Trial P S T f.p H W n :=
      ⟨i,f.leader,.short,h,i.margin_short f.leader,len⟩
    let v := Trial.tryFlat g j (List.Perm.refl _) (sm H) Plan.nil
    cases v.val with
    | yes a => exact ⟨a,(cost.plus v.bill).up⟩
    | no e =>
      let w := afterShort g j e
      exact ⟨w.val,((cost.plus v.bill).plus w.bill).up⟩
  else
    have ht := lt_of_not_ge h
    have j : Trial P S T f.p W H n :=
      ⟨i,f.leader,.long,i.pw,i.margin_long f.leader ht.le,len⟩
    let v := Trial.tryFlat g j (List.Perm.refl _) (sm W) Plan.nil
    cases v.val with
    | yes a => exact ⟨a,(cost.plus v.bill).up⟩
    | no e =>
      let w := afterLong g j ht e
      exact ⟨w.val,(cost.plus v.bill).plus w.bill⟩

theorem Cut.start (k : Cut l W) (val : ∀ p ∈ l, p.valid) (total : area l ≤ 1) :
    Start k.pre k.item k.post := by
  have hv : ∀ p ∈ k.pre ++ k.item :: k.post, p.valid :=
    fun p hp => val p (k.perm.mem_iff.mp hp)
  simp only [List.forall_mem_append,List.forall_mem_cons] at hv
  rw [← area_perm k.perm,area_append,area_cons] at total
  exact ⟨fun p hp => ⟨k.tall _ hp,(hv.1 _ hp).2⟩,
    fun p hp => (hv.1 _ hp).1,List.forall_mem_cons.mpr ⟨⟨hv.2.1.1,le_rfl⟩,
      fun p hp => ⟨(hv.2.2 _ hp).1,k.short p hp⟩⟩,
    hv.2.1.2,by linarith only [total],k.fits,k.cross⟩

def pack (M : Model) (l : Tiles) (sides : ∀ p ∈ l, p.valid)
    (total : area l ≤ 1) : Job M l.length 32 (Plan l W H) := by
  let b := Bill.scans M l.length 20
  if h : width l ≤ W then
    exact ⟨Plan.row h (fun p hp => (sides p hp).2.trans Hgt.le),b.up⟩
  else
    have hn : 0 < l.length := by
      by_contra! z
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z),width_nil] at h
      exact h Wpos.le
    let g := grid M l.length hn
    let k := cut l W Wpos.le (lt_of_not_ge h)
    let v := startPack g (k.start sides total) k.perm.length_eq.le
    let gridCost : Bill M l.length 1 :=
      Bill.ticksOnly (10*slots M l.length+10*(l.length+1)) (by
        have := slots_bound M l.length; unfold quota; omega)
    exact ⟨v.val.perm k.perm,((b.plus gridCost).plus (k.bill le_rfl)).plus v.bill⟩

def upright (p : Tile) := if p.w ≤ p.h then p else p.turn

theorem upright_valid (p : Tile) (h : p.w ≤ 1 ∧ p.h ≤ 1) : (upright p).valid := by
  unfold upright
  split
  · exact ⟨by assumption,h.2⟩
  · exact ⟨(lt_of_not_ge (by assumption)).le,h.1⟩

theorem upright_bag (l : Tiles) : bag (l.map upright) = bag l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih,upright];split <;> simp

theorem upright_area (l : Tiles) : area (l.map upright) = area l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons,area_cons,area_cons,ih]
    unfold upright
    split <;> simp

def solve (M : Model) (l : Tiles) (sides : ∀ p ∈ l, p.w ≤ 1 ∧ p.h ≤ 1)
    (total : area l ≤ 1) : Job M l.length 33 (Plan l W H) := by
  have hv : ∀ p ∈ l.map upright, p.valid := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact upright_valid q (sides q hq)
  let a := pack M (l.map upright) hv ((upright_area l).trans_le total)
  let cost : Bill M l.length 32 :=
    ⟨a.bill.ticks,a.bill.probes,a.bill.linear.trans (by rw [List.length_map]),
      a.bill.lookup.trans (by rw [List.length_map])⟩
  exact ⟨a.val.congr (upright_bag l),cost.plus (.scans M l.length 8)⟩

end Universal.Alg
