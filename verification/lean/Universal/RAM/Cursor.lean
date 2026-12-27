import Universal.RAM.Lists

/-! # Consuming a prefix

The weights in both theorems are visits to the consumed prefix,
including one end test. The shared tail is passed by pointer. -/

noncomputable section
namespace Universal.RAM
open Alg

structure Read where
  g : Config
  l : Tiles
  z : ℝ
  o : Desc Tile.h l

namespace Read
def work (i : Read) := scan i.l i.z i.o
def arg : Ctx Read (Tiles × ℝ) :=
  ⟨Read.g,fun i => (i.l,i.z),fun i => i.work.visits⟩
def val (i : Read) := (i.work.val,i.work.rest)
def back : Ctx (Config × ℝ × ℝ × Tiles) (ℝ × ℝ × Tiles) := ⟨Prod.fst,Prod.snd,fun _ => 0⟩

theorem reads : Has arg val := by
  let q := back.input
  apply recursive (fun _ => 0) 2
    (((q.fst.add q.snd.fst).pair q.snd.snd).inl (D := Tiles × ℝ))
  let d := arg.reweight fun _ => 0
  have s : Has d Read.l := d.input.fst
  have z : Has d Read.z := d.input.snd
  apply Makes.list s
  · refine (d.zero.pair d.nil).res.inl.makes ?_
    rintro ⟨⟨g,_|⟨t,l⟩,z,o⟩,e⟩
    · exact .stop rfl (by omega)
    · contradiction
  · have a := (s.res (p := fun i => i.l ≠ [])).head fun i => i.2
    apply Makes.split (z.res.lt a.h)
    · refine (a.w.pair (s.tail.pair z).res).res.inr.makes ?_
      rintro ⟨⟨⟨g,_|⟨t,l⟩,z,o⟩,e⟩,h⟩
      · exact (e rfl).elim
      change z < t.h at h
      let j : Read := ⟨g,l,z,(List.pairwise_cons.mp o).2⟩
      exact .back j (g,t.w,val j) rfl (by simp [back,val,j,work,Alg.scan,h]) rfl rfl
        (by simp [back,arg,work,Alg.scan,h,j]; omega)
    · refine (d.zero.pair s).res.res.inl.makes ?_
      rintro ⟨⟨⟨g,_|⟨t,l⟩,z,o⟩,e⟩,h⟩
      · exact (e rfl).elim
      change ¬z < t.h at h
      exact .stop (by simp [val,work,Alg.scan,h]) (by omega)
end Read

structure Take where
  g : Config
  s : Items
  z : ℝ
  h : 0 ≤ z

namespace Take
def work (i : Take) := Alg.run i.s i.z i.h
def arg : Ctx Take (Items × ℝ) :=
  ⟨Take.g,fun i => (i.s,i.z),fun i => i.work.visits⟩
def val (i : Take) := (i.work.head,i.work.rest)
def back : Ctx (Config × Item × Items × Items) (Item × Items × Items) := ⟨Prod.fst,Prod.snd,fun _ => 0⟩

theorem take : Has arg val := by
  let q := back.input
  apply recursive (fun _ => 0) 2
    (((q.fst.cons q.snd.fst).pair q.snd.snd).inl (D := Items × ℝ))
  let d := arg.reweight fun _ => 0
  have s : Has d Take.s := d.input.fst
  have z : Has d Take.z := d.input.snd
  apply Makes.list s
  · refine (d.nil.pair d.nil).res.inl.makes ?_
    rintro ⟨⟨g,_|⟨t,l⟩,z,o⟩,e⟩
    · exact .stop rfl (by omega)
    · contradiction
  · have a := (s.res (p := fun i => i.s ≠ [])).head fun i => i.2
    apply Makes.split (a.q.w.le z.res)
    · refine (a.pair (s.tail.res.pair (z.res.sub a.q.w))).res.inr.makes ?_
      rintro ⟨⟨⟨g,_|⟨t,l⟩,z,o⟩,e⟩,h⟩
      · exact (e rfl).elim
      change t.q.w ≤ z at h
      let j : Take := ⟨g,l,z-t.q.w,sub_nonneg.mpr h⟩
      exact .back j (g,t,val j) rfl (by simp [back,val,j,work,Alg.run,h]) rfl rfl
        (by simp [back,arg,work,Alg.run,h,j]; omega)
    · refine (d.nil.pair s).res.res.inl.makes ?_
      rintro ⟨⟨⟨g,_|⟨t,l⟩,z,o⟩,e⟩,h⟩
      · exact (e rfl).elim
      change ¬t.q.w ≤ z at h
      exact .stop (by simp [val,work,Alg.run,h]) (by omega)
end Take

theorem Has.takeRun {I A : Type} {c : Ctx I A} {s : I → Items} {z : I → ℝ}
    (h : Has c s) (u : Has c z) (b : ∀ i, 0 ≤ z i)
    (n : Bound c (fun i => (Alg.run (s i) (z i) (b i)).visits)) :
    Has c fun i => ((Alg.run (s i) (z i) (b i)).head,(Alg.run (s i) (z i) (b i)).rest) :=
  Take.take.use (fun i => ⟨c.g i,s i,z i,b i⟩) (h.pair u) n

end Universal.RAM
