import Universal.RAM.Counting
import Universal.RAM.Probe
import Universal.RAM.Run

/-! # Operational cost with the loops expanded

The first counter charges fixed-size instructions, including control,
copies, list and array storage, and all pending returns. The second
counts in-place iterations of Probe, each of which costs constant
time and uses the same registers. Thus the two counters add for time
while the first alone bounds allocated words up to a constant factor. -/

noncomputable section
namespace Universal.RAM
open Alg

inductive Steps (g : Config) (t : Tables) : {A B : Type} → Code A B → A → B → ℕ → ℕ → Prop where
  | atom {A B : Type} {f : A → B} (ok : Op f) (x : A) : Steps g t (.atom ok) x (f x) 1 0
  | pair {X A B : Type} {p : Code X A} {q : Code X B} {x : X} {a : A} {b : B} {i j u v : ℕ} :
    Steps g t p x a i u → Steps g t q x b j v → Steps g t (.pair p q) x (a,b) (i+j+1) (u+v)
  | seq {A B C : Type} {p : Code A B} {q : Code B C} {a : A} {b : B} {c : C} {i j u v : ℕ} :
    Steps g t p a b i u → Steps g t q b c j v → Steps g t (.seq p q) a c (i+j+1) (u+v)
  | yes {A B : Type} {p : Code A Bool} {q r : Code A B} {a : A} {b : B} {i j u v : ℕ} :
    Steps g t p a true i u → Steps g t q a b j v → Steps g t (.branch p q r) a b (i+j+1) (u+v)
  | no {A B : Type} {p : Code A Bool} {q r : Code A B} {a : A} {b : B} {i j u v : ℕ} :
    Steps g t p a false i u → Steps g t r a b j v → Steps g t (.branch p q r) a b (i+j+1) (u+v)
  | head {A : Type} (a : A) (s : List A) : Steps g t .head (a :: s) a 1 0
  | get {A : Type} (a : A) : Steps g t .get (some a) a 1 0
  | getL {A B : Type} (a : A) : Steps g t (Code.getL (B := B)) (.inl a) a 1 0
  | getR {B A : Type} (b : B) : Steps g t (Code.getR (A := A)) (.inr b) b 1 0
  | tile (a : Tile) : Steps g t .tile (a.w,a.h,a.label) a 1 0
  | item (a : Item) : Steps g t .item (a.p,a.q) a 1 0
  | cat {A : Type} {s r l : List A} {i : ℕ} :
    AppendTo r s l i → Steps g t .cat (s,r) l i 0
  | rev {A : Type} {s r : List A} {i : ℕ} :
    Reverse s [] r i → Steps g t .rev s r i 0
  | cut {A : Type} {s a b : List A} {i k : ℕ} :
    SplitAt k s a b i → Steps g t .cut (k,s) (a,b) i 0
  | sort {A : Type} {m i : ℕ} {s : List (ℕ × A)} {r : List A} :
    Counting m s r i → Steps g t .sort (m,s) r i 0
  | size {A : Type} (a : A) : Steps g t .size a t.size 1 0
  | lookup {x : ℝ} {b : ℕ × ℝ} {k : ℕ} :
    0 < g.n → 0 < x → x ≤ 1 → Access g t x b k → Steps g t .lookup x b 1 k
  | done {A B C : Type} {p : Code A (B ⊕ C × A)} {q : Code (C × B) (B ⊕ A)}
      {x : A} {y : B} {i u : ℕ} :
    Steps g t p x (.inl y) i u → Steps g t (.call p q) x y (i+1) u
  | back {A B C : Type} {p : Code A (B ⊕ C × A)} {q : Code (C × B) (B ⊕ A)}
      {x a : A} {b y : B} {c : C} {i j k u v w : ℕ} :
    Steps g t p x (.inr (c,a)) i u → Steps g t (.call p q) a b j v →
    Steps g t q (c,b) (.inl y) k w → Steps g t (.call p q) x y (i+j+k+2) (u+v+w)
  | again {A B C : Type} {p : Code A (B ⊕ C × A)} {q : Code (C × B) (B ⊕ A)}
      {x a z : A} {b y : B} {c : C} {i j k l u v w r : ℕ} :
    Steps g t p x (.inr (c,a)) i u → Steps g t (.call p q) a b j v →
    Steps g t q (c,b) (.inr z) k w → Steps g t (.call p q) z y l r →
    Steps g t (.call p q) x y (i+j+k+l+3) (u+v+w+r)

variable {A B : Type} {g : Config} {p : Code A B} {x : A} {y : B} {k : ℕ}

theorem Eval.expand (h : Eval g p x y k) :
    ∃ a b, Steps g (tables g) p x y a b ∧ a ≤ 3*k ∧ b ≤ 18*rate g.m g.n*k := by
  induction h with
  | atom ok x => exact ⟨_,_,.atom ok x,by decide,Nat.zero_le _⟩
  | head a s => exact ⟨_,_,.head a s,by decide,Nat.zero_le _⟩
  | get a => exact ⟨_,_,.get a,by decide,Nat.zero_le _⟩
  | getL a => exact ⟨_,_,.getL a,by decide,Nat.zero_le _⟩
  | getR a => exact ⟨_,_,.getR a,by decide,Nat.zero_le _⟩
  | item a => exact ⟨_,_,.item a,by decide,Nat.zero_le _⟩
  | tile a => exact ⟨_,_,.tile a,by decide,Nat.zero_le _⟩
  | cat s r => exact ⟨_,_,.cat (append_to s r),by omega,Nat.zero_le _⟩
  | rev s =>
    have t := reverse s []
    rw [List.append_nil] at t
    exact ⟨_,_,.rev t,by omega,Nat.zero_le _⟩
  | cut i s =>
    obtain ⟨_,t,w⟩ := split_at i s
    exact ⟨_,_,.cut t,by omega,Nat.zero_le _⟩
  | sort m s =>
    obtain ⟨_,t,w⟩ := counting m s
    exact ⟨_,_,.sort t,by omega,Nat.zero_le _⟩
  | size a => exact ⟨_,_,.size a,by decide,Nat.zero_le _⟩
  | lookup hn x a b =>
    refine ⟨_,_,.lookup hn a b (access g hn x a b),by decide,?_⟩
    rw [mul_one]
    exact (locate _ _ _ _).bound
  | pair _ _ t s | seq _ _ t s | yes _ _ t s | no _ _ t s =>
    obtain ⟨_,_,a,_,_⟩ := t
    obtain ⟨_,_,b,_,_⟩ := s
    first | refine ⟨_,_,a.pair b,?_,?_⟩ | refine ⟨_,_,a.seq b,?_,?_⟩ |
      refine ⟨_,_,a.yes b,?_,?_⟩ | refine ⟨_,_,a.no b,?_,?_⟩
    all_goals simp only [mul_add,mul_one];omega
  | done _ t =>
    obtain ⟨_,_,a,_,_⟩ := t
    exact ⟨_,_,a.done,by omega,by rw [mul_add];omega⟩
  | back _ _ _ t s r =>
    obtain ⟨_,_,a,_,_⟩ := t
    obtain ⟨_,_,b,_,_⟩ := s
    obtain ⟨_,_,c,_,_⟩ := r
    exact ⟨_,_,a.back b c,by omega,by simp only [mul_add];omega⟩
  | again _ _ _ _ t s r q =>
    obtain ⟨_,_,a,_,_⟩ := t
    obtain ⟨_,_,b,_,_⟩ := s
    obtain ⟨_,_,c,_,_⟩ := r
    obtain ⟨_,_,d,_,_⟩ := q
    exact ⟨_,_,a.again b c d,by omega,by simp only [mul_add];omega⟩

end Universal.RAM
