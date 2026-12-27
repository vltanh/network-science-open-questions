module

public meta import Lean.Elab.Command
import all HakimiCircuits.Absolute
import all HakimiCircuits.Affine
import all HakimiCircuits.Attain
import all HakimiCircuits.Bypass
import all HakimiCircuits.Circuits
import all HakimiCircuits.Extrema
import all HakimiCircuits.Hub
import all HakimiCircuits.Line
import all HakimiCircuits.Main
import all HakimiCircuits.Matrix
import all HakimiCircuits.Offer
import all HakimiCircuits.Optimize
import all HakimiCircuits.PathGap
import all HakimiCircuits.Peak
import all HakimiCircuits.Product
import all HakimiCircuits.Reverse
import all HakimiCircuits.Rounding
import all HakimiCircuits.Small
import all HakimiCircuits.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `HakimiCircuitsChallenge.score_iff,
    `HakimiCircuitsChallenge.hub_identity,
    `HakimiCircuitsChallenge.score_affine,
    `HakimiCircuitsChallenge.improve_one,
    `HakimiCircuitsChallenge.offers_small,
    `HakimiCircuitsChallenge.threshold_iff,
    `HakimiCircuitsChallenge.optimal_iff,
    `HakimiCircuitsChallenge.pool_tie,
    `HakimiCircuitsChallenge.restricted_extrema,
    `HakimiCircuitsChallenge.marked_bound,
    `HakimiCircuitsChallenge.rounded_paths,
    `HakimiCircuitsChallenge.peak_list,
    `HakimiCircuitsChallenge.peak_partition,
    `HakimiCircuitsChallenge.paths_peak,
    `HakimiCircuitsChallenge.paths_two,
    `HakimiCircuitsChallenge.path_band,
    `HakimiCircuitsChallenge.circuit_peak,
    `HakimiCircuitsChallenge.degree_cap,
    `HakimiCircuitsChallenge.large_pair,
    `HakimiCircuitsChallenge.run_band]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`HakimiCircuits).isPrefixOf mod then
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
