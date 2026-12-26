module

public meta import Lean.Elab.Command
import all BridgeRange.Assembly
import all BridgeRange.Blocks
import all BridgeRange.Cuts
import all BridgeRange.Defs
import all BridgeRange.Graph
import all BridgeRange.Join
import all BridgeRange.Matching
import all BridgeRange.Minimum
import all BridgeRange.Partition
import all BridgeRange.Robust
import all BridgeRange.Split
import all BridgeRange.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `BridgeRangeChallenge.bridgeless_iff,
    `BridgeRangeChallenge.spectrum,
    `BridgeRangeChallenge.minimum_count,
    `BridgeRangeChallenge.exchange,
    `BridgeRangeChallenge.matching,
    `BridgeRangeChallenge.some_bridge,
    `BridgeRangeChallenge.partition_gap]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`BridgeRange).isPrefixOf mod then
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
