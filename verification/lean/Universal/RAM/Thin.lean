import Universal.RAM.Interface

/-! # Sweeping the thin part of a strip -/

noncomputable section
namespace Universal.RAM
open Alg

section
variable {M : Model} {n : ℕ} {s l : Items} {r b : ℝ} {p : Item}
    (hr : 0 < r) (len : l.length ≤ n) (o : Desc Tile.h (pads l))
    (h : ∀ p ∈ pads l, p.h ≤ p.w ∧ p.w ≤ r/2)
    (t : 2*area (pads l)+r^2/8 ≤ b*r)

theorem thin_nil (e : l = []) : (thinStrip M n l r b hr len o h t).val.output.data = [] := by
  subst l
  rfl

def thinTest (p : Item) (s : Items) (r b : ℝ) (o : Desc Tile.h (pads (p :: s)))
    (h : ∀ p ∈ pads s, p.w ≤ r/2) :=
  (sweep (Cursor.start [] false (b+r/2) (fun _ => .nil)) r (r/2) p s o h).result

theorem thin_yes (e : l = p :: s) (o' : Desc Tile.h (pads (p :: s)))
    (h' : ∀ p ∈ pads s, p.w ≤ r/2) {a : Canvas (raw (p :: s)) (Free [] r (b+r/2) (r/2))}
    (v : thinTest p s r b o' h' = .yes a) :
    (thinStrip M n l r b hr len o h t).val.output.data = shift a.data (-0) (-(r/2)) := by
  subst l
  unfold thinTest at v
  rw [thinStrip]
  dsimp only
  erw [match_yes v]
  rfl

include hr h t in
theorem thin_no (e : l = p :: s)
    (f : Crash [] r (r/2) (b+r/2-p.q.h) p.q.w (pads s)) : False := by
  subst l
  have hp := (List.forall_mem_cons.mp h).1
  have g := shelf_bound f hp.2 (by linarith) (by simp)
  rw [area_nil,width_nil] at g
  rw [pads_cons] at t
  linarith only [g,t,mul_le_mul_of_nonneg_right hp.1 p.q.hn,sq_nonneg (p.q.h-r/4)]
end

theorem Has.thinStrip {I A : Type} {c : Ctx I A} {l : I → Items} {r b : I → ℝ}
    (scale : Scale c) (x : Has c l) (u : Has c r) (v : Has c b)
    (hr : ∀ i, 0 < r i) (len : ∀ i, (l i).length ≤ (c.g i).n)
    (o : ∀ i, Desc Tile.h (pads (l i)))
    (h : ∀ i, ∀ p ∈ pads (l i), p.h ≤ p.w ∧ p.w ≤ r i/2)
    (t : ∀ i, 2*Universal.area (pads (l i))+r i^2/8 ≤ b i*r i) :
    Has c fun i => (Alg.thinStrip (c.g i).m (c.g i).n (l i) (r i) (b i)
      (hr i) (len i) (o i) (h i) (t i)).val.output.data := by
  apply x.byList
  · intro J j e
    exact (c.pull j).nil.congr fun i => (thin_nil _ _ _ _ _ (e i)).symm
  intro J j p s e a d
  let y := (u.div c.two).pull j
  have os (i : J) : Desc Tile.h (pads (p i :: s i)) := by rw [← e];exact o _
  have hs (i : J) : ∀ t ∈ pads (s i), t.w ≤ r (j i)/2 := by
    intro q hq
    apply (h (j i) q _).2
    rw [e,pads_cons]
    exact .tail _ hq
  have n : Size (c.pull j) (fun i => p i :: s i) :=
    (scale.pull j).size fun i => by rw [← e];exact len _
  have ns : Size (c.pull j) s := n.tail
  have test : Has (c.pull j) (fun i => picture (thinTest (p i) (s i) (r (j i)) (b (j i))
      (os i) (hs i))) :=
    (c.pull j).nil.sweep (c.pull j).nil_size a d ns ((c.pull j).flag false)
      (u.pull j) ((v.pull j).add y) y (fun _ _ => .nil) os hs (by simp)
  apply test.canvasCases (n.map (fun _ => Item.p))
  · intro K k z hz f
    apply (f.move ((c.pull j).zero.negativeR.pull k) (y.negativeR.pull k)).has.congr
    intro i
    exact (thin_yes _ _ _ _ _ (e _) _ _ (hz i)).symm
  · intro K k fail _
    exact Has.impossible fun i => thin_no (hr _) (h _) (t _) (e _) (fail i)

end Universal.RAM
