import Universal.RAM.Flat

/-! # Filling to a threshold and removing a labelled piece -/

noncomputable section
namespace Universal.RAM
open Alg

namespace FillTo

abbrev I := Config × Tiles × {z : ℝ // 0 ≤ z}
def c : Ctx I (Tiles × ℝ) := ⟨Prod.fst,fun i => (i.2.1,i.2.2.1),fun i => i.2.1.length⟩
def d : Ctx (Config × Tile × Tiles × Tiles) (Tile × Tiles × Tiles) :=
  ⟨Prod.fst,Prod.snd,fun _ => 0⟩
def result (i : I) := fillTo i.2.1 i.2.2 i.2.2.2
def val (i : I) := ((result i).used,(result i).rest)

theorem machine : Has c val := by
  have t := d.input
  apply recursive (fun _ => 0) 2
    (((t.fst.cons t.snd.fst).pair t.snd.snd).inl (D := Tiles × ℝ))
  let a := c.reweight fun _ => 0
  have l : Has a fun i => i.2.1 := a.input.fst
  have z : Has a fun i => i.2.2.1 := a.input.snd
  apply Makes.list l
  · refine (a.nil.pair a.nil).res.inl.makes ?_
    rintro ⟨⟨g,_|⟨p,r⟩,b⟩,h⟩
    · exact .stop rfl (by omega)
    · contradiction
  have p := (l.res (p := fun i => i.2.1 ≠ [])).head fun i => i.2
  apply Makes.split (z.res.le p.areaT)
  · refine (p.single.pair l.tail.res).res.inl.makes ?_
    rintro ⟨⟨⟨g,_|⟨p,r⟩,z,hz⟩,e⟩,h⟩
    · exact (e rfl).elim
    change z ≤ p.area at h
    exact .stop (by simp [val,result,fillTo,h]) (by omega)
  · refine (p.pair (l.tail.res.pair (z.res.sub p.areaT))).res.inr.makes ?_
    rintro ⟨⟨⟨g,_|⟨p,r⟩,z,hz⟩,e⟩,h⟩
    · exact (e rfl).elim
    change ¬z ≤ p.area at h
    let i : I := (g,r,⟨z-p.area,by linarith⟩)
    exact .back i (g,p,val i) rfl (by simp [d,val,result,i,fillTo,h]) rfl rfl
      (by simp [c,d,i];omega)

end FillTo

namespace Remove

abbrev I := {i : Config × Tile × Tiles // i.2.1 ∈ i.2.2}
def c : Ctx I (Tile × Tiles) := ⟨fun i => i.1.1,fun i => i.1.2,fun i => i.1.2.2.length⟩
def d : Ctx (Config × Tile × Tiles) (Tile × Tiles) := ⟨Prod.fst,Prod.snd,fun _ => 0⟩
def val (i : I) := (Alg.pull i.1.2.1 i.1.2.2 i.2).val

theorem machine : Has c val := by
  apply recursive (fun _ => 0) 2 ((d.input.fst.cons d.input.snd).inl (D := Tile × Tiles))
  let a := c.reweight fun _ => 0
  have p : Has a fun i => i.1.2.1 := a.input.fst
  have l : Has a fun i => i.1.2.2 := a.input.snd
  have q := l.head fun i => List.ne_nil_of_mem i.2
  apply Makes.split ((p.w.eq q.w).both ((p.h.eq q.h).both (p.label.neq q.label)))
  · refine l.tail.res.inl.makes ?_
    rintro ⟨⟨⟨g,p,_|⟨q,r⟩⟩,h⟩,e⟩
    · cases h
    change p.w = q.w ∧ p.h = q.h ∧ p.label = q.label at e
    exact .stop (by simp only [val,Alg.pull,dite_eq_left e,List.tail_cons]) (by omega)
  · refine (q.pair (p.pair l.tail)).res.inr.makes ?_
    rintro ⟨⟨⟨g,p,_|⟨q,r⟩⟩,h⟩,e⟩
    · cases h
    change ¬(p.w = q.w ∧ p.h = q.h ∧ p.label = q.label) at e
    change p ∈ q :: r at h
    have inR := (List.mem_cons.mp h).resolve_left fun b => e (by rw [b];simp)
    let i : I := ⟨(g,p,r),inR⟩
    exact .back i (g,q,val i) rfl (by simp [val,d,i,Alg.pull,e]) rfl rfl
      (by simp [c,d,i];omega)

end Remove

variable {I A : Type} {c : Ctx I A} {l : I → Tiles} {p : I → Tile} {z : I → ℝ}

theorem Has.fill (s : Has c l) (n : Size c l) (x : Has c z) (h : ∀ i, 0 ≤ z i) :
    Has c fun i => ((fillTo (l i) (z i) (h i)).used,(fillTo (l i) (z i) (h i)).rest) :=
  FillTo.machine.use (fun i => (c.g i,l i,⟨z i,h i⟩)) (s.pair x) n.len

theorem Has.remove (s : Has c l) (n : Size c l) (x : Has c p) (h : ∀ i, p i ∈ l i) :
    Has c fun i => (Alg.pull (p i) (l i) (h i)).val :=
  Remove.machine.use (fun i => ⟨(c.g i,p i,l i),h i⟩) (x.pair s) n.len

theorem Size.remove (n : Size c l) (h : ∀ i, p i ∈ l i) :
    Size c fun i => (Alg.pull (p i) (l i) (h i)).val :=
  n.le fun i => Nat.le_of_succ_le (Alg.pull _ _ (h i)).property.length_eq.le

theorem Size.ofParts (n : Size c l) (f : I → Tile → Prop) [∀ i, DecidablePred (f i)] :
    Size c (fun i => (Alg.parts (l i) (f i)).yes) ∧ Size c (fun i => (Alg.parts (l i) (f i)).no) :=
  n.parts fun i => (Alg.parts (l i) (f i)).perm

theorem Size.ofFill (n : Size c l) (h : ∀ i, 0 ≤ z i) :
    Size c (fun i => (fillTo (l i) (z i) (h i)).used) ∧
    Size c (fun i => (fillTo (l i) (z i) (h i)).rest) :=
  n.parts fun i => List.Perm.of_eq (fillTo _ _ (h i)).eq.symm

end Universal.RAM
