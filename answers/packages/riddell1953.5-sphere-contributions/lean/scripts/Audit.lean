module

public meta import Lean.Elab.Command
import all SphereContributions.Bounds
import all SphereContributions.ColourDefs
import all SphereContributions.Colouring
import all SphereContributions.Convergence
import all SphereContributions.Correction
import all SphereContributions.Cotrees
import all SphereContributions.Cuts
import all SphereContributions.Cycles
import all SphereContributions.Defs
import all SphereContributions.Forest
import all SphereContributions.Geometry
import all SphereContributions.KernelDefs
import all SphereContributions.Limit
import all SphereContributions.Mesh
import all SphereContributions.Palette
import all SphereContributions.Partition
import all SphereContributions.Results
import all SphereContributions.SeriesDefs
import all SphereContributions.Splice
import all SphereContributions.Support
import all SphereContributions.Survival
import all SphereContributions.Theta
import all SphereContributions.Virial
import all SphereContributions.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `SphereContributionsChallenge.cuts_exact,
    `SphereContributionsChallenge.count_available,
    `SphereContributionsChallenge.stars_eq,
    `SphereContributionsChallenge.support_cut,
    `SphereContributionsChallenge.scale_integral,
    `SphereContributionsChallenge.diagram_mesh,
    `SphereContributionsChallenge.uniform_mesh,
    `SphereContributionsChallenge.mesh_error,
    `SphereContributionsChallenge.stars_nonempty,
    `SphereContributionsChallenge.contribution_pos,
    `SphereContributionsChallenge.relative_limit,
    `SphereContributionsChallenge.virial_eq,
    `SphereContributionsChallenge.virial_limit,
    `SphereContributionsChallenge.forest_cover,
    `SphereContributionsChallenge.cotrees,
    `SphereContributionsChallenge.symanzik_bound,
    `SphereContributionsChallenge.density_integrable,
    `SphereContributionsChallenge.correction_limit,
    `SphereContributionsChallenge.theta_evaluation,
    `SphereContributionsChallenge.theta_coefficient,
    `SphereContributionsChallenge.palette_sum,
    `SphereContributionsChallenge.palette_avoid,
    `SphereContributionsChallenge.geometric_colour]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SphereContributions).isPrefixOf mod then
      for decl in data.constNames do
        let deps ← liftCoreM <| collectAxioms decl
        unless deps.all allowed.contains do
          throwError m!"Unexpected axiom dependency in {decl} among {deps}"
        if targets.contains decl then
          logInfo m!"{decl} uses {deps}"
          seen := seen.insert decl
  for target in targets do
    unless seen.contains target do
      throwError m!"Missing target {target}"

#audit_package
