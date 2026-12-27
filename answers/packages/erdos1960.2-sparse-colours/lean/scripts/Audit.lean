module

public meta import Lean.Elab.Command
import all SparseColours.Arcs
import all SparseColours.Chain
import all SparseColours.Clock
import all SparseColours.Colours
import all SparseColours.Cross
import all SparseColours.Definitions
import all SparseColours.Deletion
import all SparseColours.Experiments
import all SparseColours.Graph
import all SparseColours.Hitting
import all SparseColours.Locks
import all SparseColours.Means
import all SparseColours.Motifs
import all SparseColours.Order
import all SparseColours.Pairs
import all SparseColours.Paths
import all SparseColours.PeelDefs
import all SparseColours.Peeling
import all SparseColours.Predict
import all SparseColours.Ranks
import all SparseColours.Relations
import all SparseColours.Setup
import all SparseColours.Tests
import all SparseColours.Variation
import all SparseColours.Wedges
import all SparseColours.Window
import all SparseColours.WindowDefs
import all SparseColours.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `SparseColoursChallenge.star_deletion,
    `SparseColoursChallenge.graph_deletion,
    `SparseColoursChallenge.charged_bound,
    `SparseColoursChallenge.test_duration,
    `SparseColoursChallenge.hit_variance,
    `SparseColoursChallenge.identify_fails,
    `SparseColoursChallenge.class_after_incident,
    `SparseColoursChallenge.class_common,
    `SparseColoursChallenge.weighted_wedges,
    `SparseColoursChallenge.retain_cost,
    `SparseColoursChallenge.rank_sets,
    `SparseColoursChallenge.rank_mass,
    `SparseColoursChallenge.rank_first,
    `SparseColoursChallenge.rank_second,
    `SparseColoursChallenge.rank_cross,
    `SparseColoursChallenge.clock_moments,
    `SparseColoursChallenge.chain_moments,
    `SparseColoursChallenge.low_moment,
    `SparseColoursChallenge.block_moment,
    `SparseColoursChallenge.lift_motif,
    `SparseColoursChallenge.sign_bound,
    `SparseColoursChallenge.arc_density,
    `SparseColoursChallenge.extreme_tests,
    `SparseColoursChallenge.interior_test,
    `SparseColoursChallenge.quantile_gap]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SparseColours).isPrefixOf mod then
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
