module

public meta import Lean.Elab.Command
import all MayerRatios.Averages
import all MayerRatios.Balanced
import all MayerRatios.Defs
import all MayerRatios.Edge
import all MayerRatios.Growth
import all MayerRatios.Layers
import all MayerRatios.Limit
import all MayerRatios.Mass
import all MayerRatios.Mixtures
import all MayerRatios.Secants
import all MayerRatios.Shift
import all MayerRatios.Thermodynamics
import all MayerRatios.Virial
import all MayerRatios.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `MayerRatiosChallenge.mixture_window,
    `MayerRatiosChallenge.mayer_ratio,
    `MayerRatiosChallenge.scale_bound,
    `MayerRatiosChallenge.log_square_loss,
    `MayerRatiosChallenge.critical_mass,
    `MayerRatiosChallenge.susceptibility,
    `MayerRatiosChallenge.edge_bound,
    `MayerRatiosChallenge.encode_errors,
    `MayerRatiosChallenge.layer_peak,
    `MayerRatiosChallenge.block_cost,
    `MayerRatiosChallenge.pressure_limit,
    `MayerRatiosChallenge.secant_bound,
    `MayerRatiosChallenge.density_limit,
    `MayerRatiosChallenge.residual_bound,
    `MayerRatiosChallenge.weighted_to_mean,
    `MayerRatiosChallenge.interval_bound,
    `MayerRatiosChallenge.entropy_tangent,
    `MayerRatiosChallenge.deficit_tail,
    `MayerRatiosChallenge.negative_tail]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MayerRatios).isPrefixOf mod then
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
