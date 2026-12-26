module

public meta import Lean.Elab.Command
import all RamseyScan.Avoid
import all RamseyScan.Bounds
import all RamseyScan.Defs
import all RamseyScan.Finite
import all RamseyScan.Geometry
import all RamseyScan.Growth
import all RamseyScan.Lower
import all RamseyScan.Moments
import all RamseyScan.Scan
import all RamseyScan.Trace
import all RamseyScan.Truncate
import all RamseyScan.Witness
import all RamseyScan.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `RamseyScanChallenge.scan_rule,
    `RamseyScanChallenge.no_birth,
    `RamseyScanChallenge.witness,
    `RamseyScanChallenge.first_pairs,
    `RamseyScanChallenge.old_identity,
    `RamseyScanChallenge.avoidance,
    `RamseyScanChallenge.ideal_unblocked,
    `RamseyScanChallenge.finite_bound,
    `RamseyScanChallenge.moment_bound,
    `RamseyScanChallenge.root_decay,
    `RamseyScanChallenge.lower_bound,
    `RamseyScanChallenge.diverges,
    `RamseyScanChallenge.first_pairs_quad,
    `RamseyScanChallenge.growth_limits,
    `RamseyScanChallenge.growth_decay,
    `RamseyScanChallenge.growing_bound,
    `RamseyScanChallenge.growing_offset]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`RamseyScan).isPrefixOf mod then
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
