module

public meta import Lean.Elab.Command
import all CliqueSubdivisions.Core
import all CliqueSubdivisions.CoreLaw
import all CliqueSubdivisions.Defs
import all CliqueSubdivisions.Inversion
import all CliqueSubdivisions.Limit
import all CliqueSubdivisions.Necessity
import all CliqueSubdivisions.Pivotal
import all CliqueSubdivisions.Poisson
import all CliqueSubdivisions.Routing
import all CliqueSubdivisions.Surplus
import all CliqueSubdivisions.Weights
import all CliqueSubdivisions.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `CliqueSubdivisionsChallenge.core_replacement,
    `CliqueSubdivisionsChallenge.uniform_core,
    `CliqueSubdivisionsChallenge.necessary,
    `CliqueSubdivisionsChallenge.degree_test,
    `CliqueSubdivisionsChallenge.clique_test,
    `CliqueSubdivisionsChallenge.first_target,
    `CliqueSubdivisionsChallenge.first_clique,
    `CliqueSubdivisionsChallenge.weight_ratio,
    `CliqueSubdivisionsChallenge.weight_iteration,
    `CliqueSubdivisionsChallenge.restriction_bound,
    `CliqueSubdivisionsChallenge.weighted_moment,
    `CliqueSubdivisionsChallenge.moment_error,
    `CliqueSubdivisionsChallenge.restricted_tail,
    `CliqueSubdivisionsChallenge.clique_limit,
    `CliqueSubdivisionsChallenge.reverse_sum,
    `CliqueSubdivisionsChallenge.reverse_bound]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`CliqueSubdivisions).isPrefixOf mod then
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
