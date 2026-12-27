import Universal.Cursor

/-! # A shelf sweep that returns coordinates or an exact failure trace -/

noncomputable section
namespace Universal.Alg

inductive Verdict (α : Type) (p : Prop) where
  | yes (a : α)
  | no (h : p)

variable {P : Tiles} {z D B u v : ℝ} {slow : Bool} {i j : Item} {s t : Items}

def chunk (P : Tiles) (B D u z x : ℝ) (a : Items) (floor : u ≤ z)
    (h : ∀ p ∈ pads a, p.h ≤ D-z) (e : x = block P z)
    (room : x + width (pads a) ≤ B) :
    Canvas (raw a) (fun p => Free P B D u p ∧ z ≤ p.y) := by
  apply (line a x z (D-z) h).mono
  intro p hp
  exact ⟨⟨(block_anti P hp.2.1).trans (e.ge.trans hp.1),floor.trans hp.2.1,
    hp.2.2.1.trans room,by linarith only [hp.2.2.2]⟩,hp.2.1⟩

structure Sweep (a : Cursor P slow D) (B u : ℝ) (i : Item) (s : Items) where
  result : Verdict (Canvas (raw (i :: s)) (Free P B D u))
    (Crash P B u (D-i.q.h) i.q.w (pads s))
  work : ℕ
  time : work ≤ a.rest.length + (s.length+1)*(30+extra P slow)

def sweepStep (a : Cursor P slow D) (B u : ℝ) (i : Item) (s : Items)
    (o : Desc Tile.h (pads (i :: s))) (sm : ∀ p ∈ pads s, p.w ≤ u)
    (next : ∀ {E : ℝ} (b : Cursor P slow E) (j : Item) (r : Items), r.length < s.length →
      Desc Tile.h (pads (j :: r)) → (∀ p ∈ pads r, p.w ≤ u) → Sweep b B u j r) :
    Sweep a B u i s := by
  let z := D-i.q.h
  let q := a.get z (by unfold z;linarith only [i.q.hp])
  have cost := q.count
  have t : q.visits + 5 ≤ a.rest.length + (s.length+1)*(30+extra P slow) := by
    rw [add_mul,one_mul]; omega
  if bad : z < u ∨ B < q.val+i.q.w then
    rw [q.hit] at bad
    exact ⟨.no (.stop bad),q.visits+5,t⟩
  else
    push Not at bad
    let r := run s (B-q.val-i.q.w) (by linarith only [bad.2])
    have h : s = r.head ++ r.rest := r.eq
    rw [h,pads_append] at sm
    rw [h,pads_cons,pads_append] at o
    obtain ⟨hi,ord⟩ := List.pairwise_cons.mp o
    have h₁ := List.forall_mem_append.mp hi
    have h₂ := List.forall_mem_append.mp sm
    have h₃ := List.pairwise_append.mp ord
    let done := chunk P B D u z q.val (i :: r.head) bad.1
      (List.forall_mem_cons.mpr ⟨by unfold z;linarith,fun p hp => by
        unfold z;linarith only [h₁.1 p hp]⟩)
      q.hit (by rw [pads_cons,width_cons];linarith only [r.fits])
    let charge := q.visits + 10 + r.visits + 10*r.head.length
    have paid : charge + q.next.rest.length ≤
        a.rest.length + (r.head.length+1)*30+extra P slow := by
      have := r.bound
      unfold charge
      omega
    match hr : r.rest with
    | [] =>
      have h' : s = r.head := by rw [hr,List.append_nil] at h;exact h
      refine ⟨.yes ((done.mono fun _ hp => hp.1).congr ?_),charge,?_⟩
      · exact congrArg (fun v => bag (raw (i :: v))) h'.symm
      · have len := congrArg List.length h'
        rw [Nat.mul_add,add_mul _ _ (extra P slow)];omega
    | j :: v =>
      have e : s.length = r.head.length+(v.length+1) := by
        have he := congrArg List.length h
        rw [hr,List.length_append,List.length_cons] at he
        exact he
      rw [hr] at h₂ h₃
      have hh := List.forall_mem_cons.mp h₂.2
      let w := next q.next j v (by omega) h₃.2.1 hh.2
      refine ⟨?_,charge+w.work,?_⟩
      · cases w.result with
        | no fail =>
          refine .no ?_
          rw [h,hr,pads_append,pads_cons]
          refine .step bad.1 (by rw [← q.hit];linarith only [r.fits]) ?_
            (fun p hp => h₃.2.2 _ hp j.q (by simp)) (List.pairwise_cons.mp h₃.2.1).1 hh.1 fail
          rw [← q.hit]
          linarith only [r.next j v hr]
        | yes sub =>
          refine .yes ?_
          have same : raw (i :: r.head) ++ raw (j :: v) = raw (i :: s) := by
            rw [hr] at h
            rw [← raw_append]
            exact congrArg raw (congrArg (List.cons i) h.symm)
          apply Canvas.congr _ (congrArg bag same)
          apply done.join sub
          · exact fun _ _ x y => .inr (.inr (.inr (y.2.2.2.trans x.2)))
          · exact fun _ x => x.1
          · exact fun _ y => ⟨y.1,y.2.1,y.2.2.1,by
              have htop := y.2.2.2
              unfold z at htop;linarith only [htop,i.q.hp]⟩
      · have ht := w.time
        rw [e]
        linarith only [ht,paid,Nat.zero_le (r.head.length*extra P slow)]

def sweep {D : ℝ} (a : Cursor P slow D) (B u : ℝ) (i : Item) (s : Items)
    (o : Desc Tile.h (pads (i :: s))) (sm : ∀ p ∈ pads s, p.w ≤ u) :
    Sweep a B u i s :=
  sweepStep a B u i s o sm (fun b j r _ ord small => sweep b B u j r ord small)
termination_by s.length

end Universal.Alg
