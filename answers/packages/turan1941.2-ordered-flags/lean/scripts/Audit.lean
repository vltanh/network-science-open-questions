module

public meta import Lean.Elab.Command
import all OrderedFlags.Branches
import all OrderedFlags.Chart
import all OrderedFlags.Clique
import all OrderedFlags.Criterion
import all OrderedFlags.Defs
import all OrderedFlags.Distinct
import all OrderedFlags.Fibers
import all OrderedFlags.Geometry
import all OrderedFlags.Line
import all OrderedFlags.Mass
import all OrderedFlags.Potential
import all OrderedFlags.Projective
import all OrderedFlags.Ratio
import all OrderedFlags.Spread
import all OrderedFlags.Streams
import all OrderedFlags.Uniform
import all OrderedFlags.Variance
import all OrderedFlags.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `OrderedFlagsChallenge.clique_bound,
    `OrderedFlagsChallenge.stream_bound,
    `OrderedFlagsChallenge.finite_criterion,
    `OrderedFlagsChallenge.uniform_bound,
    `OrderedFlagsChallenge.ratio_bound,
    `OrderedFlagsChallenge.distinct_bound,
    `OrderedFlagsChallenge.line_bound,
    `OrderedFlagsChallenge.projective_bound]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`OrderedFlags).isPrefixOf mod then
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
