module

public meta import Lean.Elab.Command
import all SeparableParts.Assemble
import all SeparableParts.Blocked
import all SeparableParts.Blocks
import all SeparableParts.Branches
import all SeparableParts.Budget
import all SeparableParts.Candidates
import all SeparableParts.Classification
import all SeparableParts.Components
import all SeparableParts.Connected
import all SeparableParts.Degrees
import all SeparableParts.Deletion
import all SeparableParts.Division
import all SeparableParts.Even
import all SeparableParts.Exchange
import all SeparableParts.Fill
import all SeparableParts.Forest
import all SeparableParts.Frequencies
import all SeparableParts.Gaps
import all SeparableParts.High
import all SeparableParts.HubMinimum
import all SeparableParts.Hubs
import all SeparableParts.Interval
import all SeparableParts.LargeStep
import all SeparableParts.LeafStep
import all SeparableParts.Main
import all SeparableParts.Maximum
import all SeparableParts.Minimum
import all SeparableParts.NearRank
import all SeparableParts.Network
import all SeparableParts.Obstructions
import all SeparableParts.PairProfile
import all SeparableParts.Partition
import all SeparableParts.Peel
import all SeparableParts.Rank
import all SeparableParts.Regular
import all SeparableParts.Residual
import all SeparableParts.Results
import all SeparableParts.Safe
import all SeparableParts.Shapes
import all SeparableParts.Sharp
import all SeparableParts.SmallCounts
import all SeparableParts.Spacing
import all SeparableParts.Terminal
import all SeparableParts.Trail
import all SeparableParts.Tree
import all SeparableParts.Triangle
import all SeparableParts.TwoBlocks
import all SeparableParts.TwoHubs
import all SeparableParts.TwoStep
import all SeparableParts.Unsafe
import all SeparableParts.Window
import all SeparableParts.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `SeparablePartsChallenge.realizes_iff,
    `SeparablePartsChallenge.one_block_iff,
    `SeparablePartsChallenge.connected_exists,
    `SeparablePartsChallenge.decomposition_counts,
    `SeparablePartsChallenge.graph_parts,
    `SeparablePartsChallenge.graph_extrema,
    `SeparablePartsChallenge.graph_interval,
    `SeparablePartsChallenge.connected_extrema,
    `SeparablePartsChallenge.graph_gaps,
    `SeparablePartsChallenge.graph_tree,
    `SeparablePartsChallenge.graph_near_rank,
    `SeparablePartsChallenge.connected_near_rank,
    `SeparablePartsChallenge.graph_lower,
    `SeparablePartsChallenge.graph_connected,
    `SeparablePartsChallenge.graph_hubs,
    `SeparablePartsChallenge.graph_alternating,
    `SeparablePartsChallenge.graph_profiles,
    `SeparablePartsChallenge.graph_cap,
    `SeparablePartsChallenge.partition_reduction]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SeparableParts).isPrefixOf mod then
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
