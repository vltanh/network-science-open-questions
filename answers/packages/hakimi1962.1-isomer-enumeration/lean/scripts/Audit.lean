module

public meta import Lean.Elab.Command
import all IsomerDelay.Alloc
import all IsomerDelay.Atlas
import all IsomerDelay.Complete
import all IsomerDelay.Cuts
import all IsomerDelay.Defs
import all IsomerDelay.Delay
import all IsomerDelay.Graph
import all IsomerDelay.Greedy
import all IsomerDelay.Join
import all IsomerDelay.Layer
import all IsomerDelay.Loose
import all IsomerDelay.Port
import all IsomerDelay.Progress
import all IsomerDelay.Promote
import all IsomerDelay.Realize
import all IsomerDelay.Records
import all IsomerDelay.Reduce
import all IsomerDelay.Schreier
import all IsomerDelay.Size
import all IsomerDelay.Volume
import all IsomerDelay.Walk
import all IsomerDelay.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `IsomerDelayChallenge.completion,
    `IsomerDelayChallenge.box,
    `IsomerDelayChallenge.row_test,
    `IsomerDelayChallenge.merge,
    `IsomerDelayChallenge.repair,
    `IsomerDelayChallenge.decrease,
    `IsomerDelayChallenge.advance,
    `IsomerDelayChallenge.binary_diameter,
    `IsomerDelayChallenge.packet_exponent,
    `IsomerDelayChallenge.layer,
    `IsomerDelayChallenge.pair_orbit,
    `IsomerDelayChallenge.key_set,
    `IsomerDelayChallenge.recover,
    `IsomerDelayChallenge.same_parent,
    `IsomerDelayChallenge.lifts,
    `IsomerDelayChallenge.automorphisms,
    `IsomerDelayChallenge.orbit_loops,
    `IsomerDelayChallenge.lift_marked,
    `IsomerDelayChallenge.table_size,
    `IsomerDelayChallenge.prefix_work,
    `IsomerDelayChallenge.fifo]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`IsomerDelay).isPrefixOf mod then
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
