module

public meta import Lean.Elab.Command
import all MedianStability.Blocks
import all MedianStability.Comparison
import all MedianStability.Defs
import all MedianStability.Extremal
import all MedianStability.Witnesses
import all MedianStability.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `MedianStabilityChallenge.switch_improves,
    `MedianStabilityChallenge.single_edge,
    `MedianStabilityChallenge.all_insertions_iff,
    `MedianStabilityChallenge.margin_bound,
    `MedianStabilityChallenge.preserves,
    `MedianStabilityChallenge.endpoint_gap,
    `MedianStabilityChallenge.stable_iff,
    `MedianStabilityChallenge.loss_bound,
    `MedianStabilityChallenge.switch_bound,
    `MedianStabilityChallenge.switch_loss,
    `MedianStabilityChallenge.majority_loss]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MedianStability).isPrefixOf mod then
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
