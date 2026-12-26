module

public meta import Lean.Elab.Command
import all CliqueScores.Bounds
import all CliqueScores.Defs
import all CliqueScores.Local
import all CliqueScores.Noise
import all CliqueScores.Precision
import all CliqueScores.Scalar
import all CliqueScores.Scores
import all CliqueScores.Sharp
import all CliqueScores.Spectral
import all CliqueScores.Stability
import all CliqueScores.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `CliqueScoresChallenge.step_interval,
    `CliqueScoresChallenge.factor_contraction,
    `CliqueScoresChallenge.scalar_error,
    `CliqueScoresChallenge.budget,
    `CliqueScoresChallenge.state_eigen,
    `CliqueScoresChallenge.quadratic_error,
    `CliqueScoresChallenge.score_gap,
    `CliqueScoresChallenge.selector,
    `CliqueScoresChallenge.score_accuracy,
    `CliqueScoresChallenge.from_power,
    `CliqueScoresChallenge.from_cube,
    `CliqueScoresChallenge.round_power,
    `CliqueScoresChallenge.from_measurements,
    `CliqueScoresChallenge.sharp_half,
    `CliqueScoresChallenge.state_bounds,
    `CliqueScoresChallenge.grid_bound,
    `CliqueScoresChallenge.update_bound,
    `CliqueScoresChallenge.propagated,
    `CliqueScoresChallenge.finite_accuracy,
    `CliqueScoresChallenge.finite_from_power,
    `CliqueScoresChallenge.finite_from_measurements,
    `CliqueScoresChallenge.local_obstruction]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`CliqueScores).isPrefixOf mod then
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
