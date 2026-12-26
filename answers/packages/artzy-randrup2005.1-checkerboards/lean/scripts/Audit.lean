module

public meta import Lean.Elab.Command
import all Checkerboards.Arithmetic
import all Checkerboards.Construction
import all Checkerboards.Counting
import all Checkerboards.Defs
import all Checkerboards.Loopless
import all Checkerboards.Mixed
import all Checkerboards.Stability
import all Checkerboards.Structure
import all Checkerboards.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `CheckerboardsChallenge.floor_formula,
    `CheckerboardsChallenge.masked,
    `CheckerboardsChallenge.rectangle,
    `CheckerboardsChallenge.rectangle_attained,
    `CheckerboardsChallenge.rectangle_equality,
    `CheckerboardsChallenge.stability,
    `CheckerboardsChallenge.loopless,
    `CheckerboardsChallenge.loopless_attained,
    `CheckerboardsChallenge.loopless_gap,
    `CheckerboardsChallenge.loopless_equality]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Checkerboards).isPrefixOf mod then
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
