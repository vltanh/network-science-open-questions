module

public meta import Lean.Elab.Command
import all TuranTriples.Blocks
import all TuranTriples.Capacity
import all TuranTriples.Checker
import all TuranTriples.Count
import all TuranTriples.Defs
import all TuranTriples.Finite
import all TuranTriples.Goodman
import all TuranTriples.Ordered
import all TuranTriples.Patterns
import all TuranTriples.Plan
import all TuranTriples.Profiles
import all TuranTriples.Results
import all TuranTriples.Rows
import all TuranTriples.Template
import all TuranTriples.Union
import all TuranTriples.Weights
import all TuranTriples.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `TuranTriplesChallenge.comparison,
    `TuranTriplesChallenge.five,
    `TuranTriplesChallenge.six,
    `TuranTriplesChallenge.blocks,
    `TuranTriplesChallenge.uniform,
    `TuranTriplesChallenge.even_bonus,
    `TuranTriplesChallenge.odd_interval,
    `TuranTriplesChallenge.odd_bonus]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TuranTriples).isPrefixOf mod then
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
