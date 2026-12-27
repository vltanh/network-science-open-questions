module

public meta import Lean.Elab.Command
import all HallPlacement.Assignment
import all HallPlacement.Placement
import all HallPlacement.Projection
import all HallPlacement.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `HallPlacementChallenge.overlap,
    `HallPlacementChallenge.dual_bound,
    `HallPlacementChallenge.priced_certificate,
    `HallPlacementChallenge.certificate,
    `HallPlacementChallenge.energy,
    `HallPlacementChallenge.product_expansion,
    `HallPlacementChallenge.placement_bound]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`HallPlacement).isPrefixOf mod then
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
