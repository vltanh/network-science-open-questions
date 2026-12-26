module

public meta import Lean.Elab.Command
import all CriticalSlope.Adapt
import all CriticalSlope.Arms
import all CriticalSlope.Changes
import all CriticalSlope.Decision
import all CriticalSlope.Defs
import all CriticalSlope.Entropy
import all CriticalSlope.Marked
import all CriticalSlope.Poisson
import all CriticalSlope.Power
import all CriticalSlope.Rate
import all CriticalSlope.Rotate
import all CriticalSlope.Shifts
import all CriticalSlope.Shortcuts
import all CriticalSlope.Tests
import all CriticalSlope.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `CriticalSlopeChallenge.arm_scale,
    `CriticalSlopeChallenge.covariance_bound,
    `CriticalSlopeChallenge.query_bound,
    `CriticalSlopeChallenge.law_deriv,
    `CriticalSlopeChallenge.cell_bound,
    `CriticalSlopeChallenge.query_cost,
    `CriticalSlopeChallenge.power_sum,
    `CriticalSlopeChallenge.shift_bound,
    `CriticalSlopeChallenge.circuit,
    `CriticalSlopeChallenge.test_bound,
    `CriticalSlopeChallenge.absorb,
    `CriticalSlopeChallenge.window,
    `CriticalSlopeChallenge.eliminate,
    `CriticalSlopeChallenge.strict_window,
    `CriticalSlopeChallenge.marked_response,
    `CriticalSlopeChallenge.marked_power,
    `CriticalSlopeChallenge.vertical,
    `CriticalSlopeChallenge.entropy_power,
    `CriticalSlopeChallenge.deficit,
    `CriticalSlopeChallenge.shortcut_slope]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`CriticalSlope).isPrefixOf mod then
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
