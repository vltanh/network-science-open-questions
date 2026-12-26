module

public meta import Lean.Elab.Command
import all RodIntegrals.Anchor
import all RodIntegrals.Boundary
import all RodIntegrals.Cells
import all RodIntegrals.Complete
import all RodIntegrals.Cutoff
import all RodIntegrals.Defs
import all RodIntegrals.Limit
import all RodIntegrals.Occupancy
import all RodIntegrals.Orders
import all RodIntegrals.Refinement
import all RodIntegrals.Threshold
import all RodIntegrals.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `RodIntegralsChallenge.normalization,
    `RodIntegralsChallenge.histogram,
    `RodIntegralsChallenge.extension_product,
    `RodIntegralsChallenge.block_size,
    `RodIntegralsChallenge.local_formula,
    `RodIntegralsChallenge.cutoff_bounds,
    `RodIntegralsChallenge.local_window,
    `RodIntegralsChallenge.window_scale,
    `RodIntegralsChallenge.local_limit,
    `RodIntegralsChallenge.complete_volume,
    `RodIntegralsChallenge.complete_law,
    `RodIntegralsChallenge.sharp_window]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`RodIntegrals).isPrefixOf mod then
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
