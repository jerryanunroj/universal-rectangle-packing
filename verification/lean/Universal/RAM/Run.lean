import Universal.RAM.Semantics

/-! # A fuel interpreter

The bound on an evaluation supplies sufficient fuel. In particular
neither the result nor its cost can depend on an arbitrary choice of
a derivation. The interpreter is mathematical, with exact real words. -/

noncomputable section
namespace Universal.RAM
open Alg
variable {A B : Type}

def run (g : Config) : ℕ → {A B : Type} → Code A B → A → Option (B × ℕ)
  | 0,_,_,_,_ => none
  | _+1,_,_,.atom (f := f) _,x => some (f x,1)
  | u+1,_,_,.pair p q,x => do
    let (a,i) ← run g u p x
    let (b,j) ← run g u q x
    return ((a,b),i+j+1)
  | u+1,_,_,.seq p q,a => do
    let (b,i) ← run g u p a
    let (c,j) ← run g u q b
    return (c,i+j+1)
  | u+1,_,_,.branch p q r,a => do
    let (b,i) ← run g u p a
    let (y,j) ← run g u (if b then q else r) a
    return (y,i+j+1)
  | _+1,_,_,.head,s => s.head?.map (·,1)
  | _+1,_,_,.get,v => v.map (·,1)
  | _+1,_,_,.getL,v => v.getLeft?.map (·,1)
  | _+1,_,_,.getR,v => v.getRight?.map (·,1)
  | _+1,_,_,.tile,(w,h,k) =>
    if t : 0 < w ∧ 0 < h then some (⟨w,h,t.1,t.2,k⟩,1) else none
  | _+1,_,_,.item,(p,q) =>
    if t : p.w ≤ q.w ∧ p.h ≤ q.h then some (⟨p,q,t.1,t.2⟩,1) else none
  | _+1,_,_,.cat,(s,t) => some (s++t,s.length+1)
  | _+1,_,_,.rev,s => some (s.reverse,s.length+1)
  | _+1,_,_,.cut,(i,s) => some ((s.take i,s.drop i),s.length+1)
  | _+1,_,_,.sort,(m,s) => some (scatter m s,5*(m+s.length)+1)
  | _+1,_,_,.size,_ => some (slots g.m g.n,1)
  | _+1,_,_,.lookup,x =>
    if t : 0 < g.n ∧ 0 < x ∧ x ≤ 1 then
      let r := locate (grid g.m g.n t.1) x t.2.1 t.2.2
      some ((r.i,r.val),1)
    else none
  | u+1,_,_,.call p q,x => do
    let (v,i) ← run g u p x
    match v with
    | .inl y => return (y,i+1)
    | .inr (c,a) =>
      let (b,j) ← run g u (.call p q) a
      let (r,k) ← run g u q (c,b)
      match r with
      | .inl y => return (y,i+j+k+2)
      | .inr z =>
        let (y,l) ← run g u (.call p q) z
        return (y,i+j+k+l+3)

theorem Eval.run_eq {g : Config} {p : Code A B} {x : A} {y : B} {t : ℕ}
    (a : Eval g p x y t) : ∀ u, t < u → run g u p x = some (y,t) := by
  induction a <;> intro u hu <;> cases u <;> try omega
  all_goals first | rfl | simp (disch := omega) [run, *,Tile.wp,Tile.hp,Item.wide,Item.high]

theorem Eval.unique {g : Config} {p : Code A B} {x : A} {y z : B} {t u : ℕ}
    (a : Eval g p x y t) (b : Eval g p x z u) : y = z ∧ t = u := by
  have e := (a.run_eq (t+u+1) (by omega)).symm.trans (b.run_eq _ (by omega))
  exact Prod.mk.inj (Option.some.inj e)

end Universal.RAM
