import Universal.RAM.Triples

/-! # Deterministic selection in the machine language

The empty sample takes a dummy base call. Even for this case we
charge the call before making the second selection. -/

noncomputable section
namespace Universal.RAM
open Alg

namespace OrderStat
abbrev Key := List ℝ × ℕ
structure Request where
  g : Config
  s : List ℝ
  k : ℕ
  ok : 0 < s.length → k < s.length

def value (u : Request) :=
  if b : 0 < u.s.length then (Alg.rank u.s u.k (u.ok b)).val else 0

abbrev NonemptyReq := {u : Request // 0 < u.s.length}

def child (u : Request) : Request :=
  ⟨u.g,ninths u.s,(ninths u.s).length/2,by omega⟩

def pivot (v : NonemptyReq) : PivotKey v.1.s :=
  if e : 0 < (ninths v.1.s).length then
    sampledPivot v.1.s e (Alg.rank _ _ (by omega))
  else tinyPivot _ v.2 (by omega)

def left (v : NonemptyReq) := less (pivot v).val v.1.s
def right (v : NonemptyReq) := more (pivot v).val v.1.s

def answer (v : NonemptyReq) : ℝ ⊕ Key :=
  if v.1.k < (left v).length then .inr (left v,v.1.k)
  else if v.1.s.length ≤ (right v).length+v.1.k then
    .inr (right v,(right v).length+v.1.k-v.1.s.length)
  else .inl (pivot v).val

def ctx : Ctx Request Key :=
  ⟨Request.g,fun u => (u.s,u.k),fun u => 50*u.s.length⟩

def back : Ctx NonemptyReq (Key × ℝ) :=
  ⟨fun v => v.1.g,fun v => ((v.1.s,v.1.k),value (child v.1)),fun v => v.1.s.length⟩

theorem pivot_value (v : NonemptyReq) :
    (if 0 < (ninths v.1.s).length then value (child v.1)
      else v.1.s.head (List.ne_nil_of_length_pos v.2)) = (pivot v).val := by
  unfold pivot
  split
  · rename_i h
    rw [value,dite_eq_left (show 0 < (child v.1).s.length from h)]
    rfl
  · rcases v with ⟨⟨g,_|⟨a,s⟩,k,t⟩,h⟩
    · exact (Nat.lt_irrefl _ h).elim
    · rfl

theorem finish : Has back answer := by
  have s : Has back (fun v => v.1.s) := back.input.fst.fst
  have k : Has back (fun v => v.1.k) := back.input.fst.snd
  have n : Size back (fun v => v.1.s) := back.base
  have x := ((back.nat 0).nlt (s.ninths n).len).ite back.input.snd
    (s.head fun v => List.ne_nil_of_length_pos v.2)
  have p : Has back (fun v => (pivot v).val) := x.congr pivot_value
  have a := s.less n p
  have b := s.more n p
  exact (k.nlt a.len).ite (a.pair k).inr
    ((s.len.nle (b.len.nadd k)).ite (b.pair ((b.len.nadd k).nsub s.len)).inr p.inl)

def L (v : NonemptyReq) (h : v.1.k < (left v).length) : Request :=
  ⟨v.1.g,left v,v.1.k,fun _ => h⟩
def R (v : NonemptyReq) (h : v.1.s.length ≤ (right v).length+v.1.k) : Request :=
  ⟨v.1.g,right v,(right v).length+v.1.k-v.1.s.length,by
    have := v.1.ok v.2
    omega⟩

theorem cases_value (v : NonemptyReq) :
    value v.1 =
    if h : v.1.k < (left v).length then value (L v h)
    else if b : v.1.s.length ≤ (right v).length+v.1.k then value (R v b)
      else (pivot v).val := by
  rw [value,dite_eq_left v.2,Alg.rank]
  unfold rankStep
  dsimp only
  by_cases h : v.1.k < (left v).length
  · rw [dite_eq_left h]
    simp only [left,pivot] at h
    rw [dite_eq_left h]
    have t : 0 < (L v h).s.length := Nat.zero_lt_of_lt h
    rw [value,dite_eq_left t]
    rfl
  · rw [dite_eq_right h]
    simp only [left,pivot] at h
    rw [dite_eq_right h]
    by_cases b : v.1.s.length ≤ (right v).length+v.1.k
    · rw [dite_eq_left b]
      simp only [right,pivot] at b
      rw [dite_eq_left b]
      have h := v.1.ok v.2
      have t : 0 < (R v b).s.length := by
        change 0 < (right v).length
        simp only [right,pivot];omega
      rw [value,dite_eq_left t]
      rfl
    · rw [dite_eq_right b]
      simp only [right,pivot] at b
      rw [dite_eq_right b]
      rfl

theorem charge (u : Request) (l : List ℝ)
    (h : l.length + max 1 (2*(ninths u.s).length) ≤ u.s.length) :
    u.s.length+1+(u.s.length+1)+2*(50*(child u).s.length+1)+2*(50*l.length+1)
      ≤ 2*(50*u.s.length+1) := by
  have := ninths_len u.s
  simp only [child]
  omega

theorem select : Has ctx value := by
  apply recursive (fun u => u.s.length) 2 finish
  let d := ctx.reweight fun u => u.s.length
  have s : Has d Request.s := d.input.fst
  apply Makes.split ((d.nat 0).nlt s.len)
  · let c := d.on (fun u => 0 < u.s.length)
    have l : Has c (fun v => v.1.s) := c.input.fst
    have a := l.ninths c.base
    have n : Size c (fun v => ninths v.1.s) := Size.of_le fun v => by
      rw [ninths_len]; exact Nat.div_le_self _ _
    refine (c.input.pair (a.pair (a.midIndex n))).inr.makes ?_
    intro v
    by_cases h : v.1.k < (left v).length
    · exact .again (child v.1) v (L v h) rfl (by rw [answer,ite_eq_left h];rfl)
        (by rw [cases_value v,dite_eq_left h]) rfl rfl rfl
        (charge v.1 (left v) (pivot v).cut.1)
    by_cases b : v.1.s.length ≤ (right v).length+v.1.k
    · exact .again (child v.1) v (R v b) rfl (by rw [answer,ite_eq_right h,ite_eq_left b];rfl)
        (by rw [cases_value v,dite_eq_right h,dite_eq_left b]) rfl rfl rfl
        (charge v.1 (right v) (pivot v).cut.2)
    refine .back (child v.1) v rfl ?_ rfl rfl ?_
    · rw [answer,ite_eq_right h,ite_eq_right b,cases_value v,dite_eq_right h,dite_eq_right b]
    · have := charge v.1 (left v) (pivot v).cut.1
      simp only [ctx,back]
      omega
  · exact d.zero.res.inl.makes fun i => .stop (by simp [value,i.2]) (by simp [ctx];omega)

end OrderStat

theorem Has.rank {I A : Type} {c : Ctx I A} {s : I → List ℝ} {k : I → ℕ}
    (a : Has c s) (n : Size c s) (b : Has c k) (h : ∀ i, k i < (s i).length) :
    Has c fun i => (Alg.rank (s i) (k i) (h i)).val := by
  let j (i : I) : OrderStat.Request := ⟨c.g i,s i,k i,fun _ => h i⟩
  apply (OrderStat.select.use j (a.pair b) (n.len.mul 50)).congr
  intro i
  simp only [OrderStat.value,j,dite_eq_left (Nat.zero_lt_of_lt (h i))]

end Universal.RAM
