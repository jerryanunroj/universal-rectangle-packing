import Universal
import Lean.Util.CollectAxioms

/-! Audit every declaration originating in a project module, including
auxiliaries. Print the public declaration names for the closed export.
This check is external to the mathematical development. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut theorems := 0
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  let mut targets : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for (n,ci) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Universal).isPrefixOf mod || mod == `Paper || mod == `Lemmas do continue
    modules := modules.insert mod
    checked := checked + 1
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "unapproved axiom {ax} used by {n}"
      seen := seen.insert ax
    if ci.isUnsafe then
      -- Lean emits a runtime implementation of the constructor discriminator.
      unless #[`Universal.Alg.Verdict.ctorIdx._impl,
          `Universal.Alg.Model.ctorIdx._impl, `Universal.RAM.Code.ctorIdx._impl].contains n do
        throwError "unexpected unsafe declaration {n}"
      continue
    if let .axiomInfo _ := ci then throwError "local axiom {n}"
    if !(`Universal).isPrefixOf n || n.isInternal || n.isInternalDetail then continue
    match ci with
    | .thmInfo _ => theorems := theorems+1
    | .defnInfo _ | .inductInfo _ | .opaqueInfo _ => pure ()
    | _ => continue
    targets := targets.push n
  if checked == 0 || targets.isEmpty then throwError "empty audit"
  for n in #[`Universal.main, `Universal.least_area, `Universal.three_tests,
      `Universal.Article.theorem_one, `Universal.Article.theorem_two,
      `Universal.Article.minimum, `Universal.Article.finite, `Universal.Article.finite_necessary,
      `Universal.Article.construction, `Universal.Alg.proposition_two, `Universal.Alg.construct,
      `Universal.RAM.uniform, `Universal.RAM.proposition_two, `Universal.RAM.program,
      `Universal.RAM.Executes.unique, `Universal.Pose.common_band, `Universal.slide_ordered,
      `Universal.Article.right_angles_iff, `Universal.Article.mixed_obstruction,
      `Universal.turn_integral, `Universal.Kept.strict_triangle, `Universal.shelf_above,
      `Universal.Request.Original, `Universal.Request.RigidPacking,
      `Universal.Request.AllFinite, `Universal.Request.rigid_iff,
      `Universal.Paper.original, `Universal.Paper.rigid_minimum,
      `Universal.Paper.theorem1, `Universal.Paper.theorem2,
      `Universal.Paper.proposition1, `Universal.Paper.proposition2,
      `Universal.Paper.minimum_areas, `Universal.Paper.finite_area_one,
      `Universal.Paper.six_percent_more, `Universal.Paper.sharp_cutoff,
      `Universal.Paper.tilted_triple, `Universal.Lemmas.lemma1,
      `Universal.Lemmas.lemma2, `Universal.Lemmas.lemma3,
      `Universal.Lemmas.lemma4, `Universal.Lemmas.lemma5,
      `Universal.Lemmas.lemma6, `Universal.Lemmas.lemma7,
      `Universal.Lemmas.lemma8, `Universal.Lemmas.lemma9,
      `Universal.Lemmas.lemma10, `Universal.Lemmas.lemma11,
      `Universal.Lemmas.lemma12, `Universal.Lemmas.lemma13,
      `Universal.Lemmas.lemma14, `Universal.Article.proposition_two,
      `Universal.Article.BoundFor, `Universal.Article.Realizes,
      `Universal.Article.placed, `Universal.Article.Fits,
      `Universal.Article.rectangle, `Universal.Article.Test,
      `Universal.Article.UniversalBox, `Universal.Article.TheoremOne,
      `Universal.Article.TheoremTwo, `Universal.PrefixCut,
      `Universal.inStack, `Universal.RAM.Steps.costed_eq,
      `Universal.orthogonal_packing, `Universal.finite_packing,
      `Universal.Groups.placement, `Universal.Long.block_cost,
      `Universal.linear_turn, `Universal.three_square,
      `Universal.arc_constants, `Universal.semicircle, `Universal.arc_room,
      `Universal.column_price, `Universal.column_identity, `Universal.column_change,
      `Universal.Tests.lengths, `Universal.Tests.raised, `Universal.Tests.placement,
      `Universal.RAM.Has.twoPiece, `Universal.Alg.two,
      `Universal.three_ineq, `Universal.Figures.Edge.layout,
      `Universal.Figures.Stacks.layout, `Universal.Figures.Stacks.marks_width,
      `Universal.Figures.Edge.raise, `Universal.Article.by_program, `Universal.Article.diagonal] do
    unless targets.contains n do throwError "missing {n}"
  IO.println s!"Checked {checked} declarations in {modules.toArray.size} modules with declarations"
  IO.println s!"Exporting {targets.size} roots including {theorems} theorems"
  IO.println s!"Axioms {seen.toArray.qsort Name.lt}"
  for n in targets.qsort Name.lt do IO.println s!"ROOT {n}"
