import Universal.RAM.Lists

/-! # Sampling by two rounds of medians of triples -/

noncomputable section
namespace Universal.RAM
open Alg
variable {I A B : Type} {c : Ctx I A} {a : I → B} {s : I → List B}

theorem Has.first (h : Has c fun i => a i :: s i) : Has c a :=
  h.headOf fun i => ⟨s i,rfl⟩

theorem Has.rest (h : Has c fun i => a i :: s i) : Has c s := h.tail

theorem Has.mid {x y z : I → ℝ} (b : Has c x) (d : Has c y) (e : Has c z) :
    Has c fun i => Alg.mid (x i) (y i) (z i) :=
  (b.min d).max (e.min (b.max d))

def tripleCtx : Ctx (Config × List ℝ) (List ℝ) := ⟨Prod.fst,Prod.snd,fun i => i.2.length⟩
def tripleBack : Ctx (Config × ℝ × List ℝ) (ℝ × List ℝ) := ⟨Prod.fst,Prod.snd,fun _ => 0⟩

theorem three : Has tripleCtx fun i => Alg.thirds i.2 := by
  apply recursive (fun _ => 0) 2
    ((tripleBack.input.fst.cons tripleBack.input.snd).inl (D := List ℝ))
  let d := tripleCtx.reweight (fun _ => 0)
  let f (i : {i : Config × List ℝ // i.2.length < 3}) := i.1
  let g (i : Config × ℝ × ℝ × ℝ × List ℝ) :=
    (i.1,i.2.1 :: i.2.2.1 :: i.2.2.2.1 :: i.2.2.2.2)
  apply Makes.cases (d.input.len.nlt (d.nat 3)) f g
  · exact fun i h => ⟨⟨i,of_decide_eq_true h⟩,rfl⟩
  · rintro ⟨u,_|⟨a,_|⟨b,_|⟨x,r⟩⟩⟩⟩ h <;>
      first | exact ⟨(u,a,b,x,r),rfl⟩ | simp [d,tripleCtx,Ctx.reweight] at h
  · refine (d.pull f).nil.inl.makes ?_
    rintro ⟨⟨u,_|⟨a,_|⟨b,_|⟨x,r⟩⟩⟩⟩,h⟩
    all_goals first | exact .stop rfl (by omega) | (simp at h;omega)
  · have l : Has (d.pull g) (fun i => i.2.1 :: i.2.2.1 :: i.2.2.2.1 :: i.2.2.2.2) :=
      (d.pull g).input
    have m := l.first.mid l.rest.first l.rest.rest.first
    refine (m.pair l.rest.rest.rest).inr.makes ?_
    rintro ⟨u,a,b,x,r⟩
    exact .back (u,r) (u,Alg.mid a b x,Alg.thirds r) rfl rfl rfl rfl
      (by simp [g,tripleCtx,tripleBack];omega)

theorem Has.thirds {l : I → List ℝ} (h : Has c l) (n : Size c l) :
    Has c fun i => Alg.thirds (l i) :=
  three.use (fun i => (c.g i,l i)) h n.len

theorem Has.ninths {l : I → List ℝ} (h : Has c l) (n : Size c l) :
    Has c fun i => Alg.ninths (l i) :=
  (h.thirds n).thirds (n.le fun i => by rw [Alg.thirds_len];omega)

theorem Has.less {l : I → List ℝ} {u : I → ℝ} (h : Has c l) (n : Size c l) (p : Has c u) :
    Has c fun i => Alg.less (u i) (l i) :=
  p.filter h n (fun i a => decide (a < u i)) ((c.each u l).input.snd.lt (c.each u l).input.fst)

theorem Has.more {l : I → List ℝ} {u : I → ℝ} (h : Has c l) (n : Size c l) (p : Has c u) :
    Has c fun i => Alg.more (u i) (l i) :=
  p.filter h n (fun i a => decide (u i < a)) ((c.each u l).input.fst.lt (c.each u l).input.snd)

end Universal.RAM
