module

public meta import Lean.Elab.Command
import all BalancedNets.Allocation
import all BalancedNets.Bound
import all BalancedNets.Bridge
import all BalancedNets.Defs
import all BalancedNets.Exact
import all BalancedNets.Extremes
import all BalancedNets.Layers
import all BalancedNets.Meaning
import all BalancedNets.Occupancy
import all BalancedNets.Pairing
import all BalancedNets.Permutation
import all BalancedNets.Rectangles
import all BalancedNets.Resampling
import all BalancedNets.Routes
import all BalancedNets.Tracing
import all BalancedNets.Transition
import all BalancedNets.Weights
import all BalancedNets.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `BalancedNetsChallenge.mass_sum,
    `BalancedNetsChallenge.uniform_full,
    `BalancedNetsChallenge.uniform_cap,
    `BalancedNetsChallenge.fraction_eq,
    `BalancedNetsChallenge.reach_final,
    `BalancedNetsChallenge.frontier_law,
    `BalancedNetsChallenge.uniform_transition,
    `BalancedNetsChallenge.constant_fraction,
    `BalancedNetsChallenge.hit_transfer,
    `BalancedNetsChallenge.transfer_bound,
    `BalancedNetsChallenge.hit_transfer_strict,
    `BalancedNetsChallenge.exterior_chance,
    `BalancedNetsChallenge.transfer_exact,
    `BalancedNetsChallenge.balanced_exists,
    `BalancedNetsChallenge.hit_extrema,
    `BalancedNetsChallenge.fraction_extrema,
    `BalancedNetsChallenge.hit_endpoints,
    `BalancedNetsChallenge.fraction_endpoints,
    `BalancedNetsChallenge.fraction_transfer_interior,
    `BalancedNetsChallenge.fraction_transfer_strict,
    `BalancedNetsChallenge.concentrated_chance,
    `BalancedNetsChallenge.uniform_minimum]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`BalancedNets).isPrefixOf mod then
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
