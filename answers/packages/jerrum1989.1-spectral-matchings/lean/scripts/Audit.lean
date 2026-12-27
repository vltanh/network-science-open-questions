module

public meta import Lean.Elab.Command
import all SpectralMatching.Augment
import all SpectralMatching.Bridge
import all SpectralMatching.Budget
import all SpectralMatching.Collision
import all SpectralMatching.Contact
import all SpectralMatching.Finite
import all SpectralMatching.Involution
import all SpectralMatching.Spectral
import all SpectralMatching.Switch
import all SpectralMatching.SwitchBounds
import all SpectralMatching.SwitchReverse
import all SpectralMatching.SwitchScale
import all SpectralMatching.SwitchTotal
import all SpectralMatching.SwitchWalk
import all SpectralMatching.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `SpectralMatchingChallenge.switch_identity,
    `SpectralMatchingChallenge.bridge_reverse,
    `SpectralMatchingChallenge.positive_perfect,
    `SpectralMatchingChallenge.ratio_scale,
    `SpectralMatchingChallenge.near_switch_bounds,
    `SpectralMatchingChallenge.collision_loss,
    `SpectralMatchingChallenge.spectral_ratio,
    `SpectralMatchingChallenge.budget_loss,
    `SpectralMatchingChallenge.spectral_budget]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SpectralMatching).isPrefixOf mod then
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
