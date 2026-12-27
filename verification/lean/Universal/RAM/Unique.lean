import Universal.RAM.Single

/-! # Determinacy of the expanded machine

Compare a run with a fuel interpreter returning both counters. Here
the tables are the canonical ones, since preparation is unique. -/

noncomputable section
namespace Universal.RAM
open Alg
variable {A B : Type}

def sortCost (m : ℕ) (s : List (ℕ × A)) :=
  m+1+2*s.length+m+((scatter m s).length+2*m+1)+1

theorem counting_cost (m : ℕ) (s : List (ℕ × A)) :
    Counting m s (scatter m s) (sortCost m s) := by
  have h := gather (bins m s).toList []
  rw [List.append_nil] at h
  have e := Counting.sort (distribute m s) h
  change Counting m s (scatter m s) (m+1+2*s.length+(bins m s).size+
    ((bins m s).toList.flatten.length + 2*(bins m s).size + 1)+1) at e
  rw [(bins_len m s).1] at e
  simpa only [sortCost,scatter,List.length_reverse] using e

theorem split_cost (i : ℕ) (s : List A) :
    SplitAt i s (s.take i) (s.drop i) (2*min i s.length+1) := by
  induction s generalizing i with
  | nil =>
    cases i
    · exact .done
    · simp only [List.length_nil,min_eq_right (Nat.zero_le _),mul_zero];exact .nil
  | cons a s ih =>
    cases i with
    | zero => simp only [min_eq_left (Nat.zero_le _),mul_zero];exact .done
    | succ i =>
      rw [List.length_cons,show 2*min (i+1) (s.length+1)+1 = 2*min i s.length+1+2 by omega]
      exact (ih i).next

def costed (g : Config) : ℕ → {A B : Type} → Code A B → A → Option (B × ℕ × ℕ)
  | 0,_,_,_,_ => none
  | _+1,_,_,.atom (f := f) _,x => some (f x,1,0)
  | u+1,_,_,.pair p q,x => do
    let (a,i,bi) ← costed g u p x
    let (b,j,bj) ← costed g u q x
    return ((a,b),i+j+1,bi+bj)
  | u+1,_,_,.seq p q,a => do
    let (b,i,bi) ← costed g u p a
    let (c,j,bj) ← costed g u q b
    return (c,i+j+1,bi+bj)
  | u+1,_,_,.branch p q r,a => do
    let (b,i,bi) ← costed g u p a
    let (y,j,bj) ← costed g u (if b then q else r) a
    return (y,i+j+1,bi+bj)
  | _+1,_,_,.head,s => s.head?.map (·,1,0)
  | _+1,_,_,.get,v => v.map (·,1,0)
  | _+1,_,_,.getL,v => v.getLeft?.map (·,1,0)
  | _+1,_,_,.getR,v => v.getRight?.map (·,1,0)
  | _+1,_,_,.tile,(w,h,k) =>
    if t : 0 < w ∧ 0 < h then some (⟨w,h,t.1,t.2,k⟩,1,0) else none
  | _+1,_,_,.item,(p,q) =>
    if t : p.w ≤ q.w ∧ p.h ≤ q.h then some (⟨p,q,t.1,t.2⟩,1,0) else none
  | _+1,_,_,.cat,(s,t) => some (s++t,2*s.length+1,0)
  | _+1,_,_,.rev,s => some (s.reverse,s.length+1,0)
  | _+1,_,_,.cut,(i,s) => some ((s.take i,s.drop i),2*min i s.length+1,0)
  | _+1,_,_,.sort,(m,s) => some (scatter m s,sortCost m s,0)
  | _+1,_,_,.size,_ => some (slots g.m g.n,1,0)
  | _+1,_,_,.lookup,x =>
    if t : 0 < g.n ∧ 0 < x ∧ x ≤ 1 then
      let r := locate (grid g.m g.n t.1) x t.2.1 t.2.2
      some ((r.i,r.val),1,r.probes)
    else none
  | u+1,_,_,.call p q,x => do
    let (v,i,bi) ← costed g u p x
    match v with
    | .inl y => return (y,i+1,bi)
    | .inr (c,a) =>
      let (b,j,bj) ← costed g u (.call p q) a
      let (r,k,bk) ← costed g u q (c,b)
      match r with
      | .inl y => return (y,i+j+k+2,bi+bj+bk)
      | .inr z =>
        let (y,l,bl) ← costed g u (.call p q) z
        return (y,i+j+k+l+3,bi+bj+bk+bl)


variable {g : Config} {p : Code A B} {x : A} {y z : B} {i j u v : ℕ}

theorem Steps.costed_eq (h : Steps g (tables g) p x y i j) :
    ∀ k, i < k → costed g k p x = some (y,i,j) := by
  induction h <;> intro k hk <;> cases k <;> try omega
  case cat h k =>
    obtain ⟨rfl,rfl⟩ := (append_to _ _).unique h
    rfl
  case rev s _ _ h k =>
    have t := reverse s []
    rw [List.append_nil] at t
    obtain ⟨rfl,rfl⟩ := t.unique h
    rfl
  case cut h k =>
    obtain ⟨rfl,rfl,rfl⟩ := (split_cost _ _).unique h
    rfl
  case sort h k =>
    obtain ⟨rfl,rfl⟩ := (counting_cost _ _).unique h
    rfl
  case lookup hn a b h k =>
    obtain ⟨rfl,rfl⟩ := (access g hn _ a b).unique h
    simp only [costed,dite_eq_left (And.intro hn (And.intro a b))]
  all_goals first | rfl | simp (disch := omega) [costed, *,Tile.wp,Tile.hp,Item.wide,Item.high]

theorem Steps.unique (a : Steps g (tables g) p x y i j) (b : Steps g (tables g) p x z u v) :
    y = z ∧ i = u ∧ j = v := by
  have e := (a.costed_eq (i+u+1) (by omega)).symm.trans (b.costed_eq _ (by omega))
  simpa only [Option.some.injEq,Prod.mk.injEq] using e

end Universal.RAM
