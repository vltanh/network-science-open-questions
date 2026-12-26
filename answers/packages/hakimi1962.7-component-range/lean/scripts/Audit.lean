module

public meta import Lean.Elab.Command
import all ComponentRange.Connected
import all ComponentRange.Defs
import all ComponentRange.Graph
import all ComponentRange.Matching
import all ComponentRange.Packing
import all ComponentRange.Parity
import all ComponentRange.Realizations
import all ComponentRange.Spectrum
import all ComponentRange.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `ComponentRangeChallenge.connected_iff,
    `ComponentRangeChallenge.spectrum,
    `ComponentRangeChallenge.interval,
    `ComponentRangeChallenge.at_least,
    `ComponentRangeChallenge.extrema,
    `ComponentRangeChallenge.peel,
    `ComponentRangeChallenge.exchange,
    `ComponentRangeChallenge.matching,
    `ComponentRangeChallenge.parity_bound,
    `ComponentRangeChallenge.narrow]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ComponentRange).isPrefixOf mod then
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
