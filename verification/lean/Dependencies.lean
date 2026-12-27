import Universal
import Lean.Util.FoldConsts

/-! Inspect transitive dependencies *within the project*. Mathlib is a
leaf here. The full export includes the dependencies in Mathlib as well.
The negative tests are accompanied by positive reachability checks. -/

open Lean

def projectModule (m : Name) : Bool :=
  (`Universal).isPrefixOf m || m == `Paper || m == `Lemmas

def projectDeps (env : Environment) (root : Name) : NameSet := Id.run do
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut out : NameSet := {}
  while !todo.isEmpty do
    let key := todo.head!
    todo := todo.tail!
    if seen.contains key then continue
    seen := seen.insert key
    let some idx := env.getModuleIdxFor? key | continue
    unless projectModule env.header.moduleNames[idx.toNat]! do continue
    let some ci := env.find? key | continue
    out := out.insert key
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  return out

set_option maxHeartbeats 0 in
run_cmd do
  let check (root : Name) (required excluded : List Name) := do
    let found := projectDeps (← getEnv) root
    for n in required do
      unless found.contains n do throwError "could not see {n} from {root}"
    for n in excluded do
      for actual in found do
        if n.isPrefixOf actual then throwError "unexpected dependency {actual} from {root}"
    IO.println s!"{root} has {found.toArray.size} project dependencies including itself"
    IO.println s!"  includes {required}"
    IO.println s!"  excludes {excluded}"
  check `Universal.Paper.original
    [`Universal.Request.Original,`Universal.Article.finite,`Universal.Request.shift_eq]
    [`Universal.Alg,`Universal.RAM]
  check `Universal.Paper.rigid_minimum
    [`Universal.Request.rigid_iff,`Universal.Request.centered_image,`Universal.Article.finite_necessary]
    [`Universal.Alg,`Universal.RAM]
  check `Universal.Paper.theorem1
    [`Universal.finite_packing,`Universal.orthogonal_packing,`Universal.triple_width,
     `Universal.Tests.placement,`Universal.column_price,`Universal.semicircle,
     `Universal.arc_constants]
    [`Universal.Alg,`Universal.RAM]
  check `Universal.Paper.proposition2
    [`Universal.RAM.program,`Universal.Alg.construct,`Universal.Alg.afterShort,`Universal.Alg.afterLong,
     `Universal.Alg.two,`Universal.RAM.Has.twoPiece,`Universal.column_price,`Universal.semicircle,
     `Universal.arc_constants]
    [`Universal.Bad,`Universal.finite_packing,`Universal.orthogonal_packing,`Universal.main]
  check `Universal.Article.by_program
    [`Universal.Article.proposition_two,`Universal.Article.diagonal,`Universal.Article.right_angles_iff]
    [`Universal.Bad,`Universal.finite_packing,`Universal.orthogonal_packing,`Universal.main]
  check `Universal.Paper.proposition1
    [`Universal.triple_width,`Universal.Pose.common_chord]
    [`Universal.finite_packing,`Universal.orthogonal_packing,`Universal.Alg,`Universal.RAM]
  for i in [1:15] do
    let key := Name.str `Universal.Lemmas ("lemma" ++ toString i)
    let found := projectDeps (← getEnv) key
    unless found.contains key do throwError "missing {key}"
    for n in [`Universal.Bad,`Universal.finite_packing,`Universal.orthogonal_packing,`Universal.main] do
      if found.contains n then throwError "{key} depends on {n}"
  IO.println "The fourteen numbered lemmas avoid Bad and the main existence theorems."
