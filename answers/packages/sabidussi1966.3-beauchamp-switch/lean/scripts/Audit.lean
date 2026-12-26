module

public meta import Lean.Elab.Command
import all BeauchampSwitch.Blocks
import all BeauchampSwitch.Defs
import all BeauchampSwitch.Family
import all BeauchampSwitch.Gain
import all BeauchampSwitch.Index
import all BeauchampSwitch.Leaf
import all BeauchampSwitch.Orders
import all BeauchampSwitch.Pair
import all BeauchampSwitch.Short
import all BeauchampSwitch.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `BeauchampSwitchChallenge.leaf_formula,
    `BeauchampSwitchChallenge.local_gain,
    `BeauchampSwitchChallenge.short_gain,
    `BeauchampSwitchChallenge.reversal,
    `BeauchampSwitchChallenge.tied_example,
    `BeauchampSwitchChallenge.unique_example,
    `BeauchampSwitchChallenge.pairing]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`BeauchampSwitch).isPrefixOf mod then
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
