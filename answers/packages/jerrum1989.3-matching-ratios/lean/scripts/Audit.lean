module

public meta import Lean.Elab.Command
import all MatchingRatio.Action
import all MatchingRatio.Aggregate
import all MatchingRatio.Amplify
import all MatchingRatio.Arc
import all MatchingRatio.Band
import all MatchingRatio.Basic
import all MatchingRatio.Bound
import all MatchingRatio.Boundary
import all MatchingRatio.Bridge
import all MatchingRatio.Cluster
import all MatchingRatio.Color
import all MatchingRatio.Comparison
import all MatchingRatio.Component
import all MatchingRatio.Counts
import all MatchingRatio.Cut
import all MatchingRatio.Defs
import all MatchingRatio.Direction
import all MatchingRatio.Double
import all MatchingRatio.Encode
import all MatchingRatio.External
import all MatchingRatio.Extra
import all MatchingRatio.Four
import all MatchingRatio.Front
import all MatchingRatio.Gap
import all MatchingRatio.Growth
import all MatchingRatio.Half
import all MatchingRatio.High
import all MatchingRatio.Layers
import all MatchingRatio.Local
import all MatchingRatio.Low
import all MatchingRatio.Mark
import all MatchingRatio.Orbits
import all MatchingRatio.Pivot
import all MatchingRatio.Rounding
import all MatchingRatio.Row
import all MatchingRatio.Score
import all MatchingRatio.Separate
import all MatchingRatio.Side
import all MatchingRatio.Spacing
import all MatchingRatio.Surplus
import all MatchingRatio.Swap
import all MatchingRatio.Tile
import all MatchingRatio.TileBridge
import all MatchingRatio.TileChoice
import all MatchingRatio.TileProduct
import all MatchingRatio.Tips
import all MatchingRatio.Transport
import all MatchingRatio.Volume
import all MatchingRatio.Witness
import all MatchingRatio.WitnessCost
import all MatchingRatio.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `MatchingRatioChallenge.amplify,
    `MatchingRatioChallenge.root_join,
    `MatchingRatioChallenge.extend_roots,
    `MatchingRatioChallenge.join_lower,
    `MatchingRatioChallenge.pair_ratio,
    `MatchingRatioChallenge.pair_lower,
    `MatchingRatioChallenge.pair_bound,
    `MatchingRatioChallenge.ratio_bound,
    `MatchingRatioChallenge.band_bound,
    `MatchingRatioChallenge.orbit_bound,
    `MatchingRatioChallenge.product_bound,
    `MatchingRatioChallenge.volume_sum,
    `MatchingRatioChallenge.bipartite,
    `MatchingRatioChallenge.side_orbits]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MatchingRatio).isPrefixOf mod then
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
