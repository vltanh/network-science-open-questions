module

public meta import Lean.Elab.Command
import all SnowballReplay.Average
import all SnowballReplay.Blocks
import all SnowballReplay.Closure
import all SnowballReplay.Design
import all SnowballReplay.File
import all SnowballReplay.Gain
import all SnowballReplay.History
import all SnowballReplay.Inversion
import all SnowballReplay.Moments
import all SnowballReplay.Replay
import all SnowballReplay.Rows
import all SnowballReplay.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `SnowballReplayChallenge.observable,
    `SnowballReplayChallenge.erasure,
    `SnowballReplayChallenge.joint,
    `SnowballReplayChallenge.baseline,
    `SnowballReplayChallenge.exact_variance,
    `SnowballReplayChallenge.expected_missed,
    `SnowballReplayChallenge.strict,
    `SnowballReplayChallenge.diagnostics,
    `SnowballReplayChallenge.goodman,
    `SnowballReplayChallenge.no_coverage,
    `SnowballReplayChallenge.count_inversion,
    `SnowballReplayChallenge.marked_inversion,
    `SnowballReplayChallenge.same_file,
    `SnowballReplayChallenge.same_average,
    `SnowballReplayChallenge.project_formula,
    `SnowballReplayChallenge.average_gain,
    `SnowballReplayChallenge.closure_mean,
    `SnowballReplayChallenge.closure_variance]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SnowballReplay).isPrefixOf mod then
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
