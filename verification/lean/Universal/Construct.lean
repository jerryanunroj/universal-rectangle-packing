import Universal.Recheck
import Universal.Wide

/-! # Height cuts, leaders, and turns producing placements -/

noncomputable section
namespace Universal.Alg

variable {l P T : Tiles} {L D m : ℝ} {S : Tile} {M : Model} {n : ℕ}

structure Slice (l : Tiles) (z : ℝ) where
  a : Tiles
  b : Tiles
  perm : (a ++ b).Perm l
  tall : ∀ p ∈ a, z < p.h
  low : ∀ p ∈ b, p.h ≤ z
  width_eq : width a = block l z
  excess_eq : excess a z = excess l z

def slice (l : Tiles) (z : ℝ) : Slice l z := by
  let s := parts l fun p => z < p.h
  have low : ∀ p ∈ s.no, p.h ≤ z := fun p hp => le_of_not_gt (s.bad p hp)
  refine ⟨s.yes,s.no,s.perm,s.good,low,?_,?_⟩
  · rw [← block_perm s.perm,block_append,block_full s.good,block_zero low,add_zero]
  · rw [← excess_perm s.perm,excess_append,excess_zero low,add_zero]

structure Top (k : Tile → ℝ) (l : Tiles) where
  p : Tile
  r : Tiles
  perm : (p :: r).Perm l
  high : ∀ q ∈ r, k q ≤ k p

def top (k : Tile → ℝ) (l : Tiles) (h : l ≠ []) : Top k l := by
  match l with
  | [] => contradiction
  | [p] => exact ⟨p,[],.refl _,by simp⟩
  | p :: q :: l =>
    let t := top k (q :: l) (by simp)
    if f : k t.p ≤ k p then
      exact ⟨p,t.p :: t.r,t.perm.cons p,List.forall_mem_cons.mpr
        ⟨f,fun x hx => (t.high _ hx).trans f⟩⟩
    else
      exact ⟨t.p,p :: t.r,(List.Perm.swap _ _ _).trans (t.perm.cons p),
        List.forall_mem_cons.mpr ⟨(lt_of_not_ge f).le,t.high⟩⟩

theorem Top.leader (t : Top Tile.w (S :: T)) : Leader S T t.p := by
  refine ⟨t.perm.mem_iff.mp (by simp),fun p hp => ?_⟩
  exact (List.forall_mem_cons.mpr ⟨le_rfl,t.high⟩ :
    ∀ q ∈ t.p :: t.r, q.w ≤ t.p.w) _ (t.perm.mem_iff.mpr hp)

def turned (hr : ∀ p ∈ l, p.h ≤ L) (hd : width l ≤ D) : Plan l L D :=
  (Plan.row hd hr).swap

def turnBox (M : Model) (n : ℕ) (l : Tiles) (L D m : ℝ) (len : l.length ≤ n)
    (hm : m < L) (hm0 : 0 ≤ m) (h : excess l m ≤ (L-m)^2/2)
    (hh : ∀ p ∈ l, p.h ≤ D) (hw : width l ≤ D) : Job M n 2 (Plan l L D) := by
  let k := turn l L m hm h
  let a : Plan k.a (width k.a) D :=
    Plan.row le_rfl (fun p hp => hh p (k.perm.mem_iff.mp (List.mem_append_left _ hp)))
  rw [← width_perm k.perm,width_append] at hw
  let b := turned k.low (by linarith only [hw,width_nn k.a] : width k.b ≤ D)
  exact ⟨(a.side b (width_nn _) (by linarith only [k.room,hm0])
    (by linarith : width k.a + (L-width k.a) ≤ L)).perm k.perm,
    (k.bill len).plus (.scans M n 20)⟩

end Universal.Alg
