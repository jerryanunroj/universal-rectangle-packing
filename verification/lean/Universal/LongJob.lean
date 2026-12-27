import Universal.Empty

/-! # The fast construction on the longer base -/

noncomputable section
namespace Universal.Alg

variable {P T R A B N : Tiles} {S F : Tile} {d L : ℝ} {M : Model} {n : ℕ}

def endLong (g : Grid M n) (i : Trial P S T F W H n)
    (k : Groups P S T F R d A B N)
    (half : Plan A (gap P/2) S.h) (whole : Plan B (gap P) S.h) :
    Job M n 15 (Answer P S T) := by
  let v := cut P H Hpos.le k.wide
  have j := asPivot k.toLong v
  have hs := i.size
  let b := v.bill (M := M) (n := n) (by omega)
  if z : N.isEmpty then
    have hn : N = [] := List.isEmpty_iff.mp z
    subst N
    let w := empty g i k j half whole
    exact ⟨w.val,b.plus w.bill⟩
  else
    have ne : N ≠ [] := by simpa using z
    have qr := k.perm.length_eq
    have ab := k.parts.length_eq
    simp only [List.length_append,List.length_cons] at qr ab
    have large : ε < gap P := i.gap_small (by linarith only [k.hpos,eps_pos])
    have few : Few N := by
      apply count_solid (fun p hp => large.trans (k.large p hp))
        (fun p hp => (k.sizes p hp).2.1)
      have r := area_perm k.perm
      have t := area_perm k.parts
      rw [area_cons,area_cons] at r
      rw [area_append] at t
      linarith only [i.budget,r,t,area_nn (A ++ B),area_nn P,F.ap]
    let w := finish M n k j (k.nonempty_room j ne) half whole (by omega) (by omega) few
    exact ⟨w.val,(b.plus w.bill).up⟩

def divide (g : Grid M n) (i : Trial P S T F W H n)
    (k : Long P S T F R d) (pass : block P (Z F)+F.h ≤ W) :
    Job M n 19 (Answer P S T) := by
  let x := parts R fun p => p.w ≤ gap P
  let y := parts x.yes fun p => gap P < p.h
  have part := (y.perm.append_right x.no).trans x.perm
  have pa : (y.yes ++ (y.no ++ x.no)).Perm R := by rwa [← List.append_assoc]
  have pb := (List.perm_append_comm_assoc y.no y.yes x.no).trans pa
  have small : Small (gap P) S.h x.yes :=
    fun p hp => ⟨(k.rem p (x.yes_mem _ hp)).1,(k.rem p (x.yes_mem _ hp)).2,x.good p hp⟩
  have sa := small.sub y.yes_mem
  have sb := small.sub y.no_mem
  let price := allowance P S F
  let u : Group P S T F W H n d y.yes :=
    ⟨i,k.gap_ok,price,k.root.symm,allowance_le k,k.target.trans k.root.le,k.uh,sa,.inl y.good⟩
  let v : Group P S T F W H n d y.no :=
    ⟨i,k.gap_ok,price,k.root.symm,allowance_le k,k.target.trans k.root.le,k.uh,sb,
      .inr (.inl fun p hp => le_of_not_gt (y.bad p hp))⟩
  let b := Bill.scans M n 60
  if ha : price ≤ area y.yes then
    let t := recheck g u (k.front pa) ha
    exact ⟨t.val,(b.plus t.bill).up⟩
  else if hb : price ≤ area y.no then
    let t := recheck g v (k.front pb) hb
    exact ⟨t.val,(b.plus t.bill).up⟩
  else
    let f := halfGap k.gap_ok sa ((lt_of_not_ge ha).le.trans k.root.ge) y.good
    let t := whole g v (k.front pb) (lt_of_not_ge hb).le
    have kg : Groups P S T F R d y.yes y.no x.no :=
      ⟨k,pass,part,sa,sb,fun p hp => lt_of_not_ge (x.bad p hp),f.fits,t.val.fits⟩
    let w := endLong g i kg f t.val
    exact ⟨w.val,(b.plus t.bill).plus w.bill⟩

def afterLong (g : Grid M n) (i : Trial P S T F W H n) (p : H < width P)
    (failed : Failure P S T F W H []) : Job M n 20 (Answer P S T) := by
  let t := pull F (S :: T) i.lead.mem
  have k := asLong i p failed t.property
  let b := Bill.scans M n 12
  if bad : W < block P (Z F)+F.h then
    let z := blocked g i k bad
    exact ⟨z.val,(b.plus z.bill).up⟩
  else
    let z := divide g i k (le_of_not_gt bad)
    exact ⟨z.val,b.plus z.bill⟩

end Universal.Alg
