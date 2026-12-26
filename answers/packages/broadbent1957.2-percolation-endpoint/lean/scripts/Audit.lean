module

public meta import Lean.Elab.Command
import all PercolationEndpoint.All
import all PercolationEndpoint.Coins
import all PercolationEndpoint.Contraction
import all PercolationEndpoint.Cycles
import all PercolationEndpoint.Defs
import all PercolationEndpoint.Exits
import all PercolationEndpoint.Growth
import all PercolationEndpoint.Line
import all PercolationEndpoint.Retention
import all PercolationEndpoint.Tail
import all PercolationEndpoint.Weights
import all PercolationEndpoint.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `PercolationEndpointChallenge.unique_line,
    `PercolationEndpointChallenge.wet_line,
    `PercolationEndpointChallenge.infinite_line,
    `PercolationEndpointChallenge.reachability,
    `PercolationEndpointChallenge.disjoint_witnesses,
    `PercolationEndpointChallenge.retention,
    `PercolationEndpointChallenge.interpolation,
    `PercolationEndpointChallenge.strict_block,
    `PercolationEndpointChallenge.growth_gap,
    `PercolationEndpointChallenge.bridge_series,
    `PercolationEndpointChallenge.endpoint_weights,
    `PercolationEndpointChallenge.harris,
    `PercolationEndpointChallenge.harris_family,
    `PercolationEndpointChallenge.first_exit,
    `PercolationEndpointChallenge.exit_rate,
    `PercolationEndpointChallenge.no_infinite_exits,
    `PercolationEndpointChallenge.cylinder_extinction,
    `PercolationEndpointChallenge.recurrent_tail]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PercolationEndpoint).isPrefixOf mod then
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
