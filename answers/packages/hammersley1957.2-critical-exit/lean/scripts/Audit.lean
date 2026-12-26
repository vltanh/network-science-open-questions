module

public meta import Lean.Elab.Command
import all CriticalExit.All
import all CriticalExit.Average
import all CriticalExit.Bound
import all CriticalExit.Coins
import all CriticalExit.Comparison
import all CriticalExit.Critical
import all CriticalExit.Defs
import all CriticalExit.Explore
import all CriticalExit.Gate
import all CriticalExit.Growth
import all CriticalExit.Law
import all CriticalExit.Local
import all CriticalExit.Loss
import all CriticalExit.Medium
import all CriticalExit.Moment
import all CriticalExit.Paths
import all CriticalExit.Phase
import all CriticalExit.Prices
import all CriticalExit.Space
import all CriticalExit.Test
import all CriticalExit.Thinning
import all CriticalExit.Tree
import all CriticalExit.Uniform
import all CriticalExit.Witness
import all CriticalExit.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `CriticalExitChallenge.column_cost,
    `CriticalExitChallenge.exit_formula,
    `CriticalExitChallenge.miss_formula,
    `CriticalExitChallenge.exact_cost,
    `CriticalExitChallenge.majorant,
    `CriticalExitChallenge.minorant,
    `CriticalExitChallenge.confined,
    `CriticalExitChallenge.cut_point,
    `CriticalExitChallenge.criterion,
    `CriticalExitChallenge.layer_bound,
    `CriticalExitChallenge.area_cost,
    `CriticalExitChallenge.refresh,
    `CriticalExitChallenge.last_visit,
    `CriticalExitChallenge.moment,
    `CriticalExitChallenge.span_witness,
    `CriticalExitChallenge.thin,
    `CriticalExitChallenge.compare,
    `CriticalExitChallenge.escape_bound,
    `CriticalExitChallenge.secant,
    `CriticalExitChallenge.response_bound,
    `CriticalExitChallenge.room,
    `CriticalExitChallenge.at_threshold,
    `CriticalExitChallenge.zero_response,
    `CriticalExitChallenge.exit_test,
    `CriticalExitChallenge.layers_nonempty,
    `CriticalExitChallenge.gate_sufficient,
    `CriticalExitChallenge.endpoint,
    `CriticalExitChallenge.last_exit_loss,
    `CriticalExitChallenge.influence_gap,
    `CriticalExitChallenge.degree_cap,
    `CriticalExitChallenge.uniform_decay,
    `CriticalExitChallenge.continuation,
    `CriticalExitChallenge.simple_tree,
    `CriticalExitChallenge.truncate,
    `CriticalExitChallenge.bundle_tree,
    `CriticalExitChallenge.separate,
    `CriticalExitChallenge.collision_count,
    `CriticalExitChallenge.graded_gap,
    `CriticalExitChallenge.rigidity,
    `CriticalExitChallenge.phase_row,
    `CriticalExitChallenge.periodic_layers]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`CriticalExit).isPrefixOf mod then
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
