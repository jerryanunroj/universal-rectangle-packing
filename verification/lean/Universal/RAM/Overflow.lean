import Universal.RAM.Hit

/-! # Width selection without sorting -/

noncomputable section
namespace Universal.RAM
open Alg

namespace Cross

def divide (i : Cross) := halves (fun p => -p.h) i.l i.pos
def cutOut (i : Cross) := Alg.cut i.l i.c i.nn i.small
def result (i : Cross) := cutData i.cutOut
def smallA (i : Cross) := i.c < width i.divide.a
def smallAE (i : Cross) := i.c < width i.divide.a + width i.divide.e

def low (i : Cross) (h : i.smallA) : Cross := ⟨i.g,i.divide.a,i.c,i.nn,h⟩
def equal (i : Cross) (a : ¬i.smallA) (b : i.smallAE) : Cross :=
  ⟨i.g,i.divide.e,i.c-width i.divide.a,sub_nonneg.mpr (le_of_not_gt a),by
    unfold smallAE at b;linarith⟩
def high (i : Cross) (b : ¬i.smallAE) : Cross :=
  ⟨i.g,i.divide.b,i.c-width (i.divide.a ++ i.divide.e),by
    rw [width_append];exact sub_nonneg.mpr (le_of_not_gt b),by
    have h := i.small
    rw [← width_perm i.divide.perm,width_append] at h
    linarith⟩

def extend (a b : Tiles) (t : Crossing) : Crossing := (a ++ t.1,t.2.1,t.2.2 ++ b)

theorem lower (i : Cross) (h : i.smallA) :
    i.result = extend [] (i.divide.e ++ i.divide.b) (i.low h).result := by
  unfold result cutOut
  rw [Alg.cut]
  unfold cutStep
  dsimp only
  unfold smallA divide at h
  rw [dite_eq_left h]
  simp only [cutData,extend,List.nil_append,List.append_assoc,divide,low]

theorem equal_case (i : Cross) (a : ¬i.smallA) (b : i.smallAE) :
    i.result = extend i.divide.a i.divide.b (i.equal a b).value := by
  unfold result cutOut
  rw [Alg.cut]
  unfold cutStep
  dsimp only
  unfold smallA divide at a
  unfold smallAE divide at b
  rw [dite_eq_right a,dite_eq_left b]
  rfl

theorem higher (i : Cross) (a : ¬i.smallA) (b : ¬i.smallAE) :
    i.result = extend (i.divide.a ++ i.divide.e) [] (i.high b).result := by
  unfold result cutOut
  rw [Alg.cut]
  unfold cutStep
  dsimp only
  unfold smallA divide at a
  unfold smallAE divide at b
  rw [dite_eq_right a,dite_eq_right b]
  simp only [cutData,extend,List.append_nil,divide,high]

abbrev Extra := Tiles × Tiles
def join : Ctx (Config × Extra × Crossing) (Extra × Crossing) :=
  ⟨Prod.fst,Prod.snd,fun j => j.2.1.1.length+j.2.2.2.2.length⟩

theorem continuation :
    Has join (fun j => (Sum.inl (extend j.2.1.1 j.2.1.2 j.2.2) : Crossing ⊕ (Tiles × ℝ))) := by
  have a := join.input.fst
  have t := join.input.snd
  have front := a.fst.cat t.fst (Size.of_le fun j => Nat.le_add_right _ _)
  have last := t.snd.snd.cat a.snd (Size.of_le fun j => Nat.le_add_left _ _)
  exact (front.pair (t.snd.fst.pair last)).inl

theorem bound (i : Cross) : i.result.2.2.length ≤ i.l.length := by
  have h := i.cutOut.perm.length_eq
  simp only [List.length_append,List.length_cons] at h
  change i.cutOut.post.length ≤ _
  omega

theorem bisect : Has ctx result := by
  apply recursive (fun i => i.l.length) 10 continuation
  let d := ctx.reweight fun i => i.l.length
  have l : Has d Cross.l := d.input.fst
  have n : Size d Cross.l := d.base
  have z : Has d Cross.c := d.input.snd
  have m : Has d (fun i => readHalves i.divide) := l.negative n pos
  have a : Has d (fun i => i.divide.a) := m.snd.fst
  have e : Has d (fun i => i.divide.e) := m.snd.snd.fst
  have b : Has d (fun i => i.divide.b) := m.snd.snd.snd
  obtain ⟨na,ne',_⟩ := n.three divide
  have w := a.width na
  apply Makes.split (z.lt w)
  · refine ((d.nil.pair (e.cat b ne')).pair (a.pair z)).res.inr.makes ?_
    intro i
    let r := i.1.low i.2
    refine .back r (i.1.g,([],i.1.divide.e ++ i.1.divide.b),r.result) rfl
      (congrArg Sum.inl (i.1.lower i.2).symm) rfl rfl ?_
    have h : 2*r.l.length ≤ i.1.l.length := i.1.divide.left
    have := i.1.pos
    have := r.bound
    simp only [join,ctx,List.length_nil]
    omega
  apply Makes.split ((z.lt (w.add (e.width ne'))).res)
  · let d' := (d.on fun i => ¬i.smallA).on fun i => i.1.smallAE
    let u (i : {i : {i : Cross // ¬i.smallA} // i.1.smallAE}) := i.1.1.equal i.1.2 i.2
    have hn : Size d' (fun i => (u i).l) := ne'.res.res
    have j : Has d' (fun i => (u i).value) := scan.use u
      (e.pair (z.sub w)).res.res hn.len
    have post : Size d' (fun i => (u i).value.2.2) := by
      apply hn.le
      intro i
      have h := congrArg List.length (u i).out.seq
      simp only [List.length_append,List.length_cons] at h
      change (u i).out.post.length ≤ _
      omega
    have first := a.res.res.cat j.fst na.res.res
    have last := j.snd.snd.cat b.res.res post
    refine (first.pair (j.snd.fst.pair last)).inl.makes ?_
    intro i
    exact .stop (i.1.1.equal_case i.1.2 i.2).symm (by simp only [ctx];omega)
  · have v := a.cat e na
    have t := z.sub (v.width (na.cat ne'))
    refine ((v.pair d.nil).pair (b.pair t)).res.res.inr.makes ?_
    intro i
    let j := i.1.1
    let r := j.high i.2
    refine .back r (j.g,(j.divide.a ++ j.divide.e,[]),r.result) rfl
      (congrArg Sum.inl (j.higher i.1.2 i.2).symm) rfl rfl ?_
    have h : 2*r.l.length ≤ j.l.length := j.divide.right
    have hh := j.divide.perm.length_eq
    have := j.pos
    have := r.bound
    simp only [join,ctx,List.length_append] at hh ⊢
    change j.l.length+1+(_+1)+10*(r.l.length+1) ≤ 10*(j.l.length+1)
    omega

end Cross

theorem Has.cross {I A : Type} {c : Ctx I A} {s : I → Tiles} {z : I → ℝ}
    (l : Has c s) (n : Size c s) (u : Has c z) (h : ∀ i, 0 ≤ z i)
    (b : ∀ i, z i < Universal.width (s i)) :
    Has c fun i => cutData (Alg.cut (s i) (z i) (h i) (b i)) :=
  Cross.bisect.use (fun i => ⟨c.g i,s i,z i,h i,b i⟩) (l.pair u) n.len

end Universal.RAM
