import Universal.RAM.Cases

/-! # List traversals

Parameters, including variable thresholds, are computed once before
a traversal. The per-element program is uniform in every accumulator
and every element that can occur in its input. -/

noncomputable section
namespace Universal.RAM
variable {I A B D X : Type} {c : Ctx I A} {s : I → List B}
    {x : I → D} {y : I → X}

abbrev Members (s : I → List B) := {p : I × B // p.2 ∈ s p.1}

def Ctx.each (c : Ctx I A) (x : I → D) (s : I → List B) :
    Ctx (Members s) (D × B) :=
  ⟨fun i => c.g i.1.1,fun i => (x i.1.1,i.1.2),fun _ => 0⟩

def Ctx.fold (c : Ctx I A) (x : I → D) (s : I → List B) (X : Type) :
    Ctx (Members s × X) ((D × B) × X) :=
  ⟨fun i => c.g i.1.1.1,fun i => ((x i.1.1.1,i.1.1.2),i.2),fun _ => 0⟩

theorem Has.fold (p : Has c x) (l : Has c s) (n : Size c s)
    (init : Has c y) (f : I → B → X → X)
    (e : Has (c.fold x s X) fun i => f i.1.1.1 i.1.1.2 i.2) :
    Has c fun i => (s i).foldr (f i) (y i) := by
  let R := {v : I × List B // v.2 ⊆ s v.1}
  let a : Ctx R (D × X × List B) :=
    ⟨fun i => c.g i.1.1,fun i => (x i.1.1,y i.1.1,i.1.2),fun i => i.1.2.length⟩
  let out (i : R) := i.1.2.foldr (f i.1.1) (y i.1.1)
  suffices h : Has a out from
    h.use (fun i => ⟨(i,s i),List.Subset.refl _⟩) (p.pair (init.pair l)) n.len
  apply recursive (fun _ => 0) 2 (e.inl (D := D × X × List B))
  let b := a.reweight (fun _ => 0)
  apply Makes.list b.input.snd.snd
  · refine b.input.snd.fst.res.inl.makes ?_
    intro i
    have hz : i.1.1.2 = [] := i.2
    have eq : y i.1.1.1 = out i.1 := by simp [out,hz]
    change Entry _ _ _ _ _ _ _ (.inl (y i.1.1.1))
    rw [eq]
    exact .done (by omega)
  · let J := {i : R // i.1.2 ≠ []}
    let g : Ctx J (D × X × List B) := b.on _
    have hd := g.input.snd.snd.head (fun i => i.2)
    refine ((g.input.fst.pair hd).pair
      (g.input.fst.pair (g.input.snd.fst.pair g.input.snd.snd.tail))).inr.makes ?_
    rintro ⟨⟨⟨i,_|⟨v,r⟩⟩,hr⟩,ne⟩
    · exact (ne rfl).elim
    let j : R := ⟨(i,r),fun _ h => hr (List.mem_cons_of_mem _ h)⟩
    let z : Members s := ⟨(i,v),hr (List.mem_cons_self ..)⟩
    exact .back j (z,out j) rfl rfl rfl rfl (by simp [a,j,Ctx.fold];omega)

theorem Has.asFold {y' : Members s → X} (e : Has (c.each x s) y') (Z : Type) :
    Has (c.fold x s Z) fun i => y' i.1 :=
  e.use (c := c.fold x s Z) (fun i => i.1) (c.fold x s Z).input.fst (Bound.by_le fun _ => le_rfl)

theorem Has.map (p : Has c x) (l : Has c s) (n : Size c s) (f : I → B → X)
    (e : Has (c.each x s) fun i => f i.1.1 i.1.2) :
    Has c fun i => (s i).map (f i) := by
  have v := p.fold l n (c.nil (B := X)) (fun i a t => f i a :: t)
    ((e.asFold (List X)).cons (c.fold x s (List X)).input.snd)
  exact v.congr fun i => by induction s i <;> simp_all only [List.foldr_cons,
    List.foldr_nil,List.map_cons,List.map_nil]

theorem Has.filter (p : Has c x) (l : Has c s) (n : Size c s) (f : I → B → Bool)
    (e : Has (c.each x s) fun i => f i.1.1 i.1.2) :
    Has c fun i => (s i).filter (f i) := by
  let d := (c.fold x s (List B)).input
  have v := p.fold l n (c.nil (B := B)) (fun i a t => if f i a then a :: t else t)
    ((e.asFold (List B)).choose (d.fst.snd.cons d.snd) d.snd)
  exact v.congr fun i => by induction s i <;> simp_all only [List.foldr_cons,
    List.foldr_nil,List.filter_cons,List.filter_nil]

end Universal.RAM
