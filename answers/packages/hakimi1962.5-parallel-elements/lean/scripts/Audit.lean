module

public meta import Lean.Elab.Command
import all ParallelElements.Defs
import all ParallelElements.Degree
import all ParallelElements.Descent
import all ParallelElements.Intervals
import all ParallelElements.Layers
import all ParallelElements.Leaf
import all ParallelElements.Matching
import all ParallelElements.Sparse
import all ParallelElements.TripleBound
import all ParallelElements.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `ParallelElementsChallenge.counts,
    `ParallelElementsChallenge.layers,
    `ParallelElementsChallenge.singleton_bounds,
    `ParallelElementsChallenge.minimum_test,
    `ParallelElementsChallenge.matching,
    `ParallelElementsChallenge.padded,
    `ParallelElementsChallenge.intervals,
    `ParallelElementsChallenge.descend]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ParallelElements).isPrefixOf mod then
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
