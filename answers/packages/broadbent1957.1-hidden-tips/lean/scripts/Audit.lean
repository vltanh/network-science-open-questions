module

public meta import Lean.Elab.Command
import all HiddenTips.Defs
import all HiddenTips.Digit
import all HiddenTips.Distance
import all HiddenTips.Fixed
import all HiddenTips.Girth
import all HiddenTips.Paths
import all HiddenTips.Radius
import all HiddenTips.Translation
import all HiddenTips.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `HiddenTipsChallenge.lower,
    `HiddenTipsChallenge.shortest,
    `HiddenTipsChallenge.invisible,
    `HiddenTipsChallenge.finite_walks,
    `HiddenTipsChallenge.separation,
    `HiddenTipsChallenge.leading,
    `HiddenTipsChallenge.recover,
    `HiddenTipsChallenge.half]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`HiddenTips).isPrefixOf mod then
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
