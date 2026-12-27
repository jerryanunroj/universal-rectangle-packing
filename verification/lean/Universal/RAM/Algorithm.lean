import Universal.RAM.Start

/-! # A uniform program on the original input

The validity proofs appear in the specification only. There is no
advice string, precomputed permutation or selected witness in the input. -/

noncomputable section
namespace Universal.RAM
open Alg

variable {I : Type} {M : I → Model} {l : I → Tiles}

def onList (M : I → Model) (l : I → Tiles) : Ctx I Tiles :=
  ⟨fun i => cfg (M i) (l i).length,l,fun i => (l i).length⟩

theorem ordered (v : ∀ i, ∀ p ∈ l i, p.valid)
    (a : ∀ i, area (l i) ≤ 1) :
    Has (onList M l) fun i => (Alg.pack (M i) (l i) (v i) (a i)).val.output.data := by
  let c := onList M l
  have z : Has c l := c.input
  have n : Size c l := c.base
  have k : Scale c := c.base
  simp only [Alg.pack]
  apply fork (fun _ => showJob) ((z.width n).le c.W)
  · intro J j h
    simp only [showJob,row_eq]
    exact (z.row n).has.pull j
  · intro J j h
    have t := (z.pull j).cross (n.pull j) (c.W.pull j) (fun _ => Wpos.le)
      (fun i => lt_of_not_ge (h i))
    simp only [showJob,perm_eq]
    apply Has.startPack (k.pull j)
    · exact t.fst
    · exact t.snd.fst
    · exact t.snd.snd

theorem unsorted (v : ∀ i, ∀ p ∈ l i, p.w ≤ 1 ∧ p.h ≤ 1)
    (a : ∀ i, area (l i) ≤ 1) :
    Has (onList M l) fun i => (Alg.solve (M i) (l i) (v i) (a i)).val.output.data := by
  let c := onList M l
  have z : Has c l := c.input
  have n : Size c l := c.base
  let u := (c.each (fun _ => ()) l).input.snd
  have r := z.simple n upright ((u.w.le u.h).ite u u.turn)
  have h (i : I) (p : Tile) (hp : p ∈ (l i).map upright) : p.valid := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact upright_valid _ (v i q hq)
  have t := ordered (M := M) h (fun i => (upright_area (l i)).trans_le (a i))
  exact t.use id r (n.map _).len (by intro i;simp [onList])

structure Instance where
  m : Model
  n : ℕ
  w : Fin n → ℝ
  h : Fin n → ℝ
  ok : Input w h

def data (i : Instance) := List.ofFn (record i.ok)
def problem : Ctx Instance Tiles := ⟨fun i => cfg i.m i.n,data,Instance.n⟩

theorem algorithm :
    Has problem fun i => (construct i.m i.w i.h i.ok).positions := by
  have v (i : Instance) (p : Tile) (hp : p ∈ data i) : p.w ≤ 1 ∧ p.h ≤ 1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨(i.ok.sides j).2.1,(i.ok.sides j).2.2.2⟩
  have a (i : Instance) : area (data i) ≤ 1 := by
    rw [data,area,mass,List.map_ofFn,List.sum_ofFn]
    exact i.ok.total
  apply (unsorted (M := Instance.m) v a).relax
  · intro i; simp [onList,problem,data]
  · intro i; rfl
  · exact Bound.by_le (fun i => List.length_ofFn.le)

/-- A fixed program, with input size independent constants, computing the
exact labelled list of placements in a linear number of macro steps. -/
theorem uniform :
    ∃ p : Code Tiles Plot, ∃ K : ℕ, ∀ (m : Model) (n : ℕ) (w h : Fin n → ℝ) (a : Input w h),
      ∃ t, Eval (cfg m n) p (List.ofFn (record a)) (construct m w h a).positions t ∧
        t ≤ K*(n+1) := by
  obtain ⟨p,K,h⟩ := algorithm
  exact ⟨p,K,fun m n w y a => h ⟨m,n,w,y,a⟩⟩

end Universal.RAM
