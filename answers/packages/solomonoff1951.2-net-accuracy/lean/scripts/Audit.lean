module

public meta import Lean.Elab.Command
import all NetAccuracy.Birthday
import all NetAccuracy.Bound
import all NetAccuracy.Budget
import all NetAccuracy.Collision
import all NetAccuracy.Comparison
import all NetAccuracy.Coupling
import all NetAccuracy.Defs
import all NetAccuracy.Deletion
import all NetAccuracy.Likelihood
import all NetAccuracy.Limit
import all NetAccuracy.Lower
import all NetAccuracy.Occupancy
import all NetAccuracy.Population
import all NetAccuracy.Roots
import all NetAccuracy.Scale
import all NetAccuracy.Scores
import all NetAccuracy.Tickets
import all NetAccuracy.Word
import all NetAccuracy.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `NetAccuracyChallenge.deletion,
    `NetAccuracyChallenge.budget_bound,
    `NetAccuracyChallenge.deletion_strict,
    `NetAccuracyChallenge.step_upper,
    `NetAccuracyChallenge.step_strict,
    `NetAccuracyChallenge.prediction_upper,
    `NetAccuracyChallenge.fixed_upper,
    `NetAccuracyChallenge.word_bridge,
    `NetAccuracyChallenge.birthday,
    `NetAccuracyChallenge.prefix_moment,
    `NetAccuracyChallenge.occupancy_moment,
    `NetAccuracyChallenge.positive_lower,
    `NetAccuracyChallenge.root,
    `NetAccuracyChallenge.prediction_root,
    `NetAccuracyChallenge.prediction_limit,
    `NetAccuracyChallenge.eventually_upper,
    `NetAccuracyChallenge.sharp_limit,
    `NetAccuracyChallenge.sparse_limit]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`NetAccuracy).isPrefixOf mod then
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
