module

public meta import Lean.Elab.Command
import all OddDiameter.AllArms
import all OddDiameter.Arms
import all OddDiameter.Balance
import all OddDiameter.Ball
import all OddDiameter.BranchCounts
import all OddDiameter.Compare
import all OddDiameter.CompareShort
import all OddDiameter.Cone
import all OddDiameter.Cover
import all OddDiameter.Defs
import all OddDiameter.Direct
import all OddDiameter.Distances
import all OddDiameter.Fees
import all OddDiameter.Five
import all OddDiameter.Flower
import all OddDiameter.Free
import all OddDiameter.Groups
import all OddDiameter.GroupsShort
import all OddDiameter.Labels
import all OddDiameter.Leaves
import all OddDiameter.Long
import all OddDiameter.Main
import all OddDiameter.Marked
import all OddDiameter.Minimum
import all OddDiameter.Model
import all OddDiameter.Outside
import all OddDiameter.Packing
import all OddDiameter.Potential
import all OddDiameter.Private
import all OddDiameter.Regular
import all OddDiameter.Relay
import all OddDiameter.Reserve
import all OddDiameter.Rich
import all OddDiameter.RichCost
import all OddDiameter.Scores
import all OddDiameter.Search
import all OddDiameter.Sharp
import all OddDiameter.Short
import all OddDiameter.TriDistance
import all OddDiameter.Triangle
import all OddDiameter.TriangleCase
import all OddDiameter.Uniform
import all OddDiameter.Units
import all OddDiameter.Walks
import all OddDiameter.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `OddDiameterChallenge.attain,
    `OddDiameterChallenge.triangle_attains,
    `OddDiameterChallenge.minimum_attained,
    `OddDiameterChallenge.run_bound,
    `OddDiameterChallenge.terminal_comparison,
    `OddDiameterChallenge.either_run,
    `OddDiameterChallenge.short_gap,
    `OddDiameterChallenge.diameter_five,
    `OddDiameterChallenge.stability,
    `OddDiameterChallenge.no_run_gap,
    `OddDiameterChallenge.large_no_run,
    `OddDiameterChallenge.eventual,
    `OddDiameterChallenge.optimum,
    `OddDiameterChallenge.optimal_runs,
    `OddDiameterChallenge.below_flower,
    `OddDiameterChallenge.minimum_lower,
    `OddDiameterChallenge.below_flower_unique,
    `OddDiameterChallenge.exceptional_unique]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`OddDiameter).isPrefixOf mod then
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
