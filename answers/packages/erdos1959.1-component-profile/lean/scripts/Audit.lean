module

public meta import Lean.Elab.Command
import all FixedEdges.Comparison
import all FixedEdges.Cutoffs
import all FixedEdges.Cycles
import all FixedEdges.Defs
import all FixedEdges.Edges
import all FixedEdges.Entries
import all FixedEdges.Fibers
import all FixedEdges.Glue
import all FixedEdges.Matching
import all FixedEdges.Product
import all FixedEdges.Profile
import all FixedEdges.Roots
import all FixedEdges.Saddle
import all FixedEdges.Sampling
import all FixedEdges.Shape
import all FixedEdges.Slots
import all FixedEdges.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `FixedEdgesChallenge.count_of_profile,
    `FixedEdgesChallenge.largest_of_profile,
    `FixedEdgesChallenge.totals,
    `FixedEdgesChallenge.surplus,
    `FixedEdgesChallenge.profile_count,
    `FixedEdgesChallenge.graph_count,
    `FixedEdgesChallenge.profile_law,
    `FixedEdgesChallenge.contains_bound,
    `FixedEdgesChallenge.cycle_bound,
    `FixedEdgesChallenge.count_error,
    `FixedEdgesChallenge.sparse_count,
    `FixedEdgesChallenge.matching_bound,
    `FixedEdgesChallenge.sparse_order,
    `FixedEdgesChallenge.comparison,
    `FixedEdgesChallenge.omitted,
    `FixedEdgesChallenge.uniform_law,
    `FixedEdgesChallenge.saddle_signs,
    `FixedEdgesChallenge.saddle_root,
    `FixedEdgesChallenge.center,
    `FixedEdgesChallenge.stationary,
    `FixedEdgesChallenge.inverse_entries,
    `FixedEdgesChallenge.determinant,
    `FixedEdgesChallenge.definite,
    `FixedEdgesChallenge.prefactor,
    `FixedEdgesChallenge.weight_of_profile,
    `FixedEdgesChallenge.retained_error,
    `FixedEdgesChallenge.cutoff_error,
    `FixedEdgesChallenge.cutoff_limit]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FixedEdges).isPrefixOf mod then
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
