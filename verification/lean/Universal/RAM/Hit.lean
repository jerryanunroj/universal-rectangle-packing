import Universal.RAM.Halves

/-! # A width crossing inside a tie block -/

noncomputable section
namespace Universal.RAM
open Alg

abbrev Crossing := Tiles × Tile × Tiles

structure Cross where
  g : Config
  l : Tiles
  c : ℝ
  nn : 0 ≤ c
  small : c < width l

namespace Cross

def ctx : Ctx Cross (Tiles × ℝ) :=
  ⟨Cross.g,fun i => (i.l,i.c),fun i => i.l.length⟩
def out (i : Cross) := Alg.hit i.l i.c i.nn i.small
def value (i : Cross) : Crossing := ((out i).pre,(out i).item,(out i).post)

theorem pos (i : Cross) : 0 < i.l.length := by
  by_contra! h
  have := i.small
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h),width_nil] at this
  exact this.not_ge i.nn

theorem ne (i : Cross) : i.l ≠ [] := List.ne_nil_of_length_pos i.pos

def push : Ctx (Config × Tile × Crossing) (Tile × Crossing) := ⟨Prod.fst,Prod.snd,fun _ => 0⟩

theorem scan : Has ctx value := by
  let v := push.input
  apply recursive (fun _ => 0) 2
    (((v.fst.cons v.snd.fst).pair v.snd.snd).inl (D := Tiles × ℝ))
  let b := ctx.reweight (fun _ => 0)
  have s : Has b Cross.l := b.input.fst
  have u : Has b Cross.c := b.input.snd
  have p := s.head ne
  apply Makes.split (u.lt p.w)
  · refine (b.nil.pair (p.pair s.tail)).res.inl.makes ?_
    rintro ⟨⟨g,_|⟨t,r⟩,z,hz,hs⟩,e⟩
    · simp at hs; linarith
    · change z < t.w at e
      exact .stop (by simp [value,out,Alg.hit,e]) (by omega)
  · refine (p.pair (s.tail.pair (u.sub p.w))).res.inr.makes ?_
    rintro ⟨⟨g,_|⟨t,r⟩,z,hz,hs⟩,e⟩
    · simp at hs;linarith
    change ¬z < t.w at e
    let a : Cross := ⟨g,r,z-t.w,by linarith,by rw [width_cons] at hs;linarith⟩
    exact .back a (g,t,value a) rfl (by simp [value,out,Alg.hit,e,a,push])
      rfl rfl (by simp [ctx,a,push];omega)

end Cross

variable {I A : Type} {c : Ctx I A} {s : I → Tiles} {z : I → ℝ}

def hitData {l : Tiles} {t : ℝ} (v : Hit l t) : Crossing := (v.pre,v.item,v.post)
def cutData {l : Tiles} {t : ℝ} (v : Cut l t) : Crossing := (v.pre,v.item,v.post)

theorem Has.hit (l : Has c s) (n : Size c s) (u : Has c z) (h : ∀ i, 0 ≤ z i)
    (b : ∀ i, z i < Universal.width (s i)) :
    Has c fun i => hitData (Alg.hit (s i) (z i) (h i) (b i)) :=
  Cross.scan.use (fun i => ⟨c.g i,s i,z i,h i,b i⟩) (l.pair u) n.len

end Universal.RAM
