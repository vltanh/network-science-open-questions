module

public meta import Lean.Elab.Command
import all FactorObstructions.Accounting
import all FactorObstructions.Assemble
import all FactorObstructions.Bipartite
import all FactorObstructions.Blend
import all FactorObstructions.Blocks
import all FactorObstructions.Budget
import all FactorObstructions.Certificate
import all FactorObstructions.ClassSize
import all FactorObstructions.Classification
import all FactorObstructions.Color
import all FactorObstructions.Contract
import all FactorObstructions.Criterion
import all FactorObstructions.Defect
import all FactorObstructions.Directions
import all FactorObstructions.Eliminate
import all FactorObstructions.ExtendCut
import all FactorObstructions.Extremes
import all FactorObstructions.FractionalCover
import all FactorObstructions.Frame
import all FactorObstructions.Gadget
import all FactorObstructions.GadgetCut
import all FactorObstructions.Graph
import all FactorObstructions.Hall
import all FactorObstructions.InnerSize
import all FactorObstructions.Interpolation
import all FactorObstructions.Join
import all FactorObstructions.LeafSize
import all FactorObstructions.Leaves
import all FactorObstructions.Matching
import all FactorObstructions.MergeColors
import all FactorObstructions.Normalized
import all FactorObstructions.OddParts
import all FactorObstructions.Omissions
import all FactorObstructions.OptimalSlope
import all FactorObstructions.Order
import all FactorObstructions.Packing
import all FactorObstructions.PairCuts
import all FactorObstructions.Parity
import all FactorObstructions.Partition
import all FactorObstructions.Penalties
import all FactorObstructions.Piece
import all FactorObstructions.Ports
import all FactorObstructions.Primitive
import all FactorObstructions.Project
import all FactorObstructions.Radius
import all FactorObstructions.Reduce
import all FactorObstructions.Regions
import all FactorObstructions.Residual
import all FactorObstructions.Root
import all FactorObstructions.Rounding
import all FactorObstructions.Series
import all FactorObstructions.Shape
import all FactorObstructions.Slack
import all FactorObstructions.Slope
import all FactorObstructions.SlotColors
import all FactorObstructions.Stability
import all FactorObstructions.Support
import all FactorObstructions.Tree
import all FactorObstructions.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `FactorObstructionsChallenge.packing_max,
    `FactorObstructionsChallenge.interpolation,
    `FactorObstructionsChallenge.capped,
    `FactorObstructionsChallenge.weighted,
    `FactorObstructionsChallenge.rigidity,
    `FactorObstructionsChallenge.optimal_iff_certificate,
    `FactorObstructionsChallenge.uniform_radius,
    `FactorObstructionsChallenge.stability,
    `FactorObstructionsChallenge.bipartite_iff,
    `FactorObstructionsChallenge.loss,
    `FactorObstructionsChallenge.loss_large_cuts,
    `FactorObstructionsChallenge.factor_threshold,
    `FactorObstructionsChallenge.criterion,
    `FactorObstructionsChallenge.budget,
    `FactorObstructionsChallenge.classification,
    `FactorObstructionsChallenge.base_shape,
    `FactorObstructionsChallenge.primitive_criterion,
    `FactorObstructionsChallenge.decompose,
    `FactorObstructionsChallenge.primitive_local,
    `FactorObstructionsChallenge.leaf_bound,
    `FactorObstructionsChallenge.allowances,
    `FactorObstructionsChallenge.order_multi,
    `FactorObstructionsChallenge.order_simple,
    `FactorObstructionsChallenge.joint]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FactorObstructions).isPrefixOf mod then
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
