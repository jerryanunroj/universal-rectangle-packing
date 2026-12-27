import Universal.RAM.Halves

/-! # Searching the breakpoint intervals

The original list is absent from the state. The state consists of
the active list, the two endpoints, the two coefficients, the scale
and the target. -/

noncomputable section
namespace Universal.RAM
open Alg

abbrev PointArg := Tiles × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

structure Points where
  g : Config
  P : Tiles
  L : ℝ
  c : ℝ
  r : ℝ
  s : Window P L c r

namespace Points

def arg (i : Points) : PointArg := (i.s.l,i.L,i.r,i.s.a,i.s.b,i.s.k,i.s.q)
def val (i : Points) := (i.s.search.a,i.s.search.b)
def d : Ctx Points PointArg := ⟨Points.g,arg,fun i => i.s.l.length⟩

abbrev N := {i : Points // 0 < i.s.l.length}
def mid (u : N) : u.1.s.Split := halves (byHeight u.1.L) u.1.s.l u.2
def cost (u : N) := integral u.1.s.l u.1.L (mid u).x + u.1.s.k*(mid u).x + u.1.s.q

theorem ev (u : N) : integral u.1.P u.1.L (mid u).x = cost u := by
  obtain ⟨p,h,e⟩ := (mid u).mem
  have g : u.1.s.a < (mid u).x ∧ (mid u).x < u.1.s.b := e ▸ u.1.s.inside p h
  exact u.1.s.value _ g.1.le g.2.le

def low (u : N) (h : cost u ≤ u.1.r) : Points :=
  { u.1 with s := u.1.s.low (mid u) ((ev u).trans_le h) }
def high (u : N) (h : ¬cost u ≤ u.1.r) : Points :=
  { u.1 with s := u.1.s.high (mid u) ((lt_of_not_ge h).le.trans_eq (ev u).symm) }

theorem low_val (u : N) (h : cost u ≤ u.1.r) : (low u h).val = u.1.val := by
  unfold val
  rw [Window.search.eq_def u.1.s]
  unfold Window.step
  rw [dite_eq_left u.2]
  dsimp only
  unfold cost mid byHeight at h
  rw [dite_eq_left h]
  rfl

theorem high_val (u : N) (h : ¬cost u ≤ u.1.r) : (high u h).val = u.1.val := by
  unfold val
  rw [Window.search.eq_def u.1.s]
  unfold Window.step
  rw [dite_eq_left u.2]
  dsimp only
  unfold cost mid byHeight at h
  rw [dite_eq_right h]
  rfl

def ret : Ctx (Config × ℝ × ℝ) (Unit × ℝ × ℝ) :=
  ⟨Prod.fst,fun x => ((),x.2),fun _ => 0⟩

theorem search : Has d val := by
  apply recursive (fun i => i.s.l.length) 4 (ret.input.snd.inl (D := PointArg))
  let b := d.reweight fun i => i.s.l.length
  have s : Has b (fun i => i.s.l) := b.input.fst
  apply Makes.split ((b.nat 0).nlt s.len)
  · let c : Ctx N PointArg := b.on _
    have l : Has c (fun u => u.1.s.l) := c.input.fst
    have n : Size c (fun u => u.1.s.l) := c.base
    have L : Has c (fun u => u.1.L) := c.input.snd.fst
    have r : Has c (fun u => u.1.r) := c.input.snd.snd.fst
    have t := c.input.snd.snd.snd
    have k : Has c (fun u => u.1.s.k) := t.snd.snd.fst
    have q : Has c (fun u => u.1.s.q) := t.snd.snd.snd
    have m : Has c (fun u => readHalves (mid u)) := l.halves n L (fun u => u.2)
    have z : Has c (fun u => (mid u).x) := m.fst
    have v := (l.excess n (L.sub z)).sub (z.sq.div c.two)
    have j : Has c cost := (v.add (k.mul z)).add q
    have a := m.snd.fst
    have e := m.snd.snd.fst
    have y := m.snd.snd.snd
    apply Makes.split (j.le r)
    · have next := a.pair (L.pair (r.pair (t.fst.pair (z.pair (k.pair q)))))
      refine (c.unit.pair next).res.inr.makes ?_
      intro i
      let u := i.1
      let w := low u i.2
      refine .back w (u.1.g,w.val) rfl (congrArg Sum.inl (low_val u i.2)) rfl rfl ?_
      have h : 2*w.s.l.length ≤ u.1.s.l.length := (mid u).left
      have := u.2
      change u.1.s.l.length+1+(0+1)+4*(w.s.l.length+1) ≤ 4*(u.1.s.l.length+1)
      omega
    · obtain ⟨na,ne,_⟩ := n.three mid
      have v := a.cat e na
      have w := v.width (na.cat ne)
      have m' := k.add w
      have q' := (q.add (v.area (na.cat ne))).sub (w.mul L)
      have next := y.pair (L.pair (r.pair (z.pair (t.snd.fst.pair (m'.pair q')))))
      refine (c.unit.pair next).res.inr.makes ?_
      intro i
      let u := i.1
      let w := high u i.2
      refine .back w (u.1.g,w.val) rfl (congrArg Sum.inl (high_val u i.2)) rfl rfl ?_
      have h : 2*w.s.l.length ≤ u.1.s.l.length := (mid u).right
      have := u.2
      change u.1.s.l.length+1+(0+1)+4*(w.s.l.length+1) ≤ 4*(u.1.s.l.length+1)
      omega
  · have t := b.input.snd.snd.snd
    refine (t.fst.pair t.snd.fst).res.inl.makes ?_
    intro i
    refine .stop ?_ (by simp only [d];omega)
    rw [val,Window.search,Window.step,dite_eq_right i.2]
    rfl

end Points
end Universal.RAM
