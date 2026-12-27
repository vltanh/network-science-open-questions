module

public meta import Lean.Elab.Command
import all TreeCounts.Bounds
import all TreeCounts.Calibrate
import all TreeCounts.Circulation
import all TreeCounts.Cofactor
import all TreeCounts.Contract
import all TreeCounts.DemandRound
import all TreeCounts.Displacement
import all TreeCounts.EdmondsCut
import all TreeCounts.FindStep
import all TreeCounts.Gap
import all TreeCounts.Graph
import all TreeCounts.Join
import all TreeCounts.Laplacian
import all TreeCounts.Lift
import all TreeCounts.Localization
import all TreeCounts.Main
import all TreeCounts.Matching
import all TreeCounts.Minimum
import all TreeCounts.Model
import all TreeCounts.Move
import all TreeCounts.OddParts
import all TreeCounts.Optimal
import all TreeCounts.Order
import all TreeCounts.Pairs
import all TreeCounts.Reduce
import all TreeCounts.Replicate
import all TreeCounts.Residual
import all TreeCounts.Resolvent
import all TreeCounts.Rounding
import all TreeCounts.Slack
import all TreeCounts.Slots
import all TreeCounts.SlotsRound
import all TreeCounts.Spectrum
import all TreeCounts.Split
import all TreeCounts.Super
import all TreeCounts.Support
import all TreeCounts.Tangency
import all TreeCounts.Target
import all TreeCounts.Variance
import all TreeCounts.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `TreeCountsChallenge.normalized_count,
    `TreeCountsChallenge.round_centre,
    `TreeCountsChallenge.proximity,
    `TreeCountsChallenge.displacement,
    `TreeCountsChallenge.no_perturbation,
    `TreeCountsChallenge.transfer,
    `TreeCountsChallenge.split_iff,
    `TreeCountsChallenge.superincreasing,
    `TreeCountsChallenge.large_card,
    `TreeCountsChallenge.triple_weight,
    `TreeCountsChallenge.triple_gap]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TreeCounts).isPrefixOf mod then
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
