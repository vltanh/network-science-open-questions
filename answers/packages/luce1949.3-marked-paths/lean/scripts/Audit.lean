module

public meta import Lean.Elab.Command
import all MarkedPaths.Complete
import all MarkedPaths.Defs
import all MarkedPaths.Paths
import all MarkedPaths.Recurrence
import all MarkedPaths.Sharp
import all MarkedPaths.Tables
import all MarkedPaths.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `MarkedPathsChallenge.complement,
    `MarkedPathsChallenge.diagonal,
    `MarkedPathsChallenge.saturation,
    `MarkedPathsChallenge.left_step,
    `MarkedPathsChallenge.right_step,
    `MarkedPathsChallenge.one_sided,
    `MarkedPathsChallenge.drop_ends,
    `MarkedPathsChallenge.overfull,
    `MarkedPathsChallenge.lookup_correct,
    `MarkedPathsChallenge.mask_bound,
    `MarkedPathsChallenge.prediction,
    `MarkedPathsChallenge.double_eq,
    `MarkedPathsChallenge.correction_eq,
    `MarkedPathsChallenge.full_formula,
    `MarkedPathsChallenge.isolate_eq,
    `MarkedPathsChallenge.deletion_formula,
    `MarkedPathsChallenge.complete_entry,
    `MarkedPathsChallenge.sharp_loss,
    `MarkedPathsChallenge.sharp_ne]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MarkedPaths).isPrefixOf mod then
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
