module

public meta import Lean.Elab.Command
import all PositiveDiameter.Blocks
import all PositiveDiameter.Capping
import all PositiveDiameter.Completion
import all PositiveDiameter.Core
import all PositiveDiameter.Defect
import all PositiveDiameter.Defs
import all PositiveDiameter.Degrees
import all PositiveDiameter.Expansion
import all PositiveDiameter.Gap
import all PositiveDiameter.Growth
import all PositiveDiameter.Projection
import all PositiveDiameter.Reduction
import all PositiveDiameter.Spine
import all PositiveDiameter.Support
import all PositiveDiameter.Twins
import all PositiveDiameter.Unique
import all PositiveDiameter.Witness
import all PositiveDiameter.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `PositiveDiameterChallenge.exact_iff,
    `PositiveDiameterChallenge.completion,
    `PositiveDiameterChallenge.clean_class,
    `PositiveDiameterChallenge.within_projection,
    `PositiveDiameterChallenge.exact_projection,
    `PositiveDiameterChallenge.twin_projection,
    `PositiveDiameterChallenge.clone_projection,
    `PositiveDiameterChallenge.order,
    `PositiveDiameterChallenge.accounting,
    `PositiveDiameterChallenge.deficit,
    `PositiveDiameterChallenge.maximum_bound,
    `PositiveDiameterChallenge.maximum_iff,
    `PositiveDiameterChallenge.completed_size,
    `PositiveDiameterChallenge.block_incidence,
    `PositiveDiameterChallenge.large_block,
    `PositiveDiameterChallenge.localized,
    `PositiveDiameterChallenge.at_most_two,
    `PositiveDiameterChallenge.distinguish,
    `PositiveDiameterChallenge.capped_order,
    `PositiveDiameterChallenge.core_bound,
    `PositiveDiameterChallenge.clone_size,
    `PositiveDiameterChallenge.without_size,
    `PositiveDiameterChallenge.growth,
    `PositiveDiameterChallenge.reduction,
    `PositiveDiameterChallenge.expansion,
    `PositiveDiameterChallenge.unique_core,
    `PositiveDiameterChallenge.classification]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PositiveDiameter).isPrefixOf mod then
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
