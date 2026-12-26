module

public meta import Lean.Elab.Command
import all Permeability.All
import all Permeability.Cells
import all Permeability.Decision
import all Permeability.Decode
import all Permeability.Defs
import all Permeability.Observation
import all Permeability.Panels
import all Permeability.Ports
import all Permeability.Recovery
import all Permeability.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `PermeabilityChallenge.metric,
    `PermeabilityChallenge.metric_minimal,
    `PermeabilityChallenge.confinement,
    `PermeabilityChallenge.same_hits,
    `PermeabilityChallenge.same_finiteness,
    `PermeabilityChallenge.short_cell,
    `PermeabilityChallenge.gap_cell,
    `PermeabilityChallenge.terminal_time,
    `PermeabilityChallenge.shell_window,
    `PermeabilityChallenge.decode,
    `PermeabilityChallenge.full_window,
    `PermeabilityChallenge.periodic_decode,
    `PermeabilityChallenge.near_hits,
    `PermeabilityChallenge.far_hits,
    `PermeabilityChallenge.reverse_ports,
    `PermeabilityChallenge.touch_time,
    `PermeabilityChallenge.panel_switch,
    `PermeabilityChallenge.packing_gap,
    `PermeabilityChallenge.dry_product,
    `PermeabilityChallenge.identify,
    `PermeabilityChallenge.joint_lower,
    `PermeabilityChallenge.covariance,
    `PermeabilityChallenge.threshold,
    `PermeabilityChallenge.adaptive_bound,
    `PermeabilityChallenge.adaptive_mean,
    `PermeabilityChallenge.concentration,
    `PermeabilityChallenge.decision]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Permeability).isPrefixOf mod then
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
