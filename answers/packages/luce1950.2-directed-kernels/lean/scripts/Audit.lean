module

public meta import Lean.Elab.Command
import all DirectedKernels.Bound
import all DirectedKernels.Centers
import all DirectedKernels.Counts
import all DirectedKernels.Defs
import all DirectedKernels.Degrees
import all DirectedKernels.Metric
import all DirectedKernels.Rectangle
import all DirectedKernels.Routes
import all DirectedKernels.Three
import all DirectedKernels.Truncation
import all DirectedKernels.Walks
import all DirectedKernels.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `DirectedKernelsChallenge.decompose,
    `DirectedKernelsChallenge.simplify,
    `DirectedKernelsChallenge.cap_legal,
    `DirectedKernelsChallenge.metric,
    `DirectedKernelsChallenge.capped_sum,
    `DirectedKernelsChallenge.parameters,
    `DirectedKernelsChallenge.heart_size,
    `DirectedKernelsChallenge.cap_size,
    `DirectedKernelsChallenge.omitted,
    `DirectedKernelsChallenge.monotone,
    `DirectedKernelsChallenge.truncation,
    `DirectedKernelsChallenge.long_bound,
    `DirectedKernelsChallenge.all_long,
    `DirectedKernelsChallenge.failure,
    `DirectedKernelsChallenge.ceiling,
    `DirectedKernelsChallenge.classification,
    `DirectedKernelsChallenge.exact_classification,
    `DirectedKernelsChallenge.exact_ceiling,
    `DirectedKernelsChallenge.three_neighbors,
    `DirectedKernelsChallenge.rectangle,
    `DirectedKernelsChallenge.lower]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`DirectedKernels).isPrefixOf mod then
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
