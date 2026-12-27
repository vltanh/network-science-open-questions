module

public meta import Lean.Elab.Command
import all DimerLimit.Activity
import all DimerLimit.Basic
import all DimerLimit.Blocks
import all DimerLimit.Boundary
import all DimerLimit.Box
import all DimerLimit.Canonical
import all DimerLimit.CanonicalLimit
import all DimerLimit.Coupling
import all DimerLimit.Cuts
import all DimerLimit.Cyclic
import all DimerLimit.Defects
import all DimerLimit.Defs
import all DimerLimit.Delete
import all DimerLimit.Gap
import all DimerLimit.GapDelete
import all DimerLimit.GapExchange
import all DimerLimit.GapLocal
import all DimerLimit.GapMass
import all DimerLimit.GapMoment
import all DimerLimit.GapOrbitStep
import all DimerLimit.GapOrbits
import all DimerLimit.GapPath
import all DimerLimit.GapThreshold
import all DimerLimit.GapWeighted
import all DimerLimit.Gradient
import all DimerLimit.Hoffman
import all DimerLimit.Ladder
import all DimerLimit.LadderBalanced
import all DimerLimit.LadderBalancedCover
import all DimerLimit.LadderBalancedDefs
import all DimerLimit.LadderBalancedLower
import all DimerLimit.LadderBalancedPaths
import all DimerLimit.LadderBalancedTransfer
import all DimerLimit.LadderBalancedUpper
import all DimerLimit.LadderBalancedWeights
import all DimerLimit.LadderBlock
import all DimerLimit.LadderCount
import all DimerLimit.LadderDefs
import all DimerLimit.LadderDegree
import all DimerLimit.LadderGraph
import all DimerLimit.LadderOdd
import all DimerLimit.LadderSplit
import all DimerLimit.LadderWitness
import all DimerLimit.Lifts
import all DimerLimit.Limit
import all DimerLimit.Local
import all DimerLimit.Marginals
import all DimerLimit.Mean
import all DimerLimit.Mode
import all DimerLimit.Model
import all DimerLimit.Orbits
import all DimerLimit.Patch
import all DimerLimit.Paths
import all DimerLimit.Periodic
import all DimerLimit.Pressure
import all DimerLimit.Profile
import all DimerLimit.Propagation
import all DimerLimit.Rates
import all DimerLimit.Reflection
import all DimerLimit.Restrict
import all DimerLimit.Saturation
import all DimerLimit.Scan
import all DimerLimit.Shrink
import all DimerLimit.Site
import all DimerLimit.Slice
import all DimerLimit.Swap
import all DimerLimit.Symmetry
import all DimerLimit.Test
import all DimerLimit.Thermo
import all DimerLimit.Tilt
import all DimerLimit.Transfer
import all DimerLimit.Triangle
import all DimerLimit.Vacancies
import all DimerLimit.Zone
import all DimerLimit.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `DimerLimitChallenge.cyclic,
    `DimerLimitChallenge.all_sizes,
    `DimerLimitChallenge.local_limit,
    `DimerLimitChallenge.thermodynamic_limit,
    `DimerLimitChallenge.attained_limit,
    `DimerLimitChallenge.local_pressure,
    `DimerLimitChallenge.saturate,
    `DimerLimitChallenge.move_profile,
    `DimerLimitChallenge.joint_triangle,
    `DimerLimitChallenge.triangle_step,
    `DimerLimitChallenge.dyadic_activities,
    `DimerLimitChallenge.log_concavity,
    `DimerLimitChallenge.realize,
    `DimerLimitChallenge.boundary,
    `DimerLimitChallenge.matching_rows,
    `DimerLimitChallenge.Ladder.ladder,
    `DimerLimitChallenge.Ladder.balanced_ladder,
    `DimerLimitChallenge.Gap.pair_bound,
    `DimerLimitChallenge.Gap.even_coeff,
    `DimerLimitChallenge.Gap.orbit_bound]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`DimerLimit).isPrefixOf mod then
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
