module

public meta import Lean.Elab.Command
import all HakimiBonds.Budget
import all HakimiBonds.Cap
import all HakimiBonds.Cuts
import all HakimiBonds.Deficit
import all HakimiBonds.Exclusion
import all HakimiBonds.Marks
import all HakimiBonds.Matrix
import all HakimiBonds.Minimum
import all HakimiBonds.Optimizers
import all HakimiBonds.Pendant
import all HakimiBonds.Reserve
import all HakimiBonds.Restore
import all HakimiBonds.Shores
import all HakimiBonds.Span
import all HakimiBonds.Sparse
import all HakimiBonds.Tight
import all HakimiBonds.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `HakimiBondsChallenge.bond_iff_minimal,
    `HakimiBondsChallenge.beta_mono,
    `HakimiBondsChallenge.support_bound,
    `HakimiBondsChallenge.beta_upper,
    `HakimiBondsChallenge.sparse,
    `HakimiBondsChallenge.minimum_test,
    `HakimiBondsChallenge.minimizer_iff,
    `HakimiBondsChallenge.reserve_iff,
    `HakimiBondsChallenge.maximum_test,
    `HakimiBondsChallenge.intervals,
    `HakimiBondsChallenge.maximizer_iff,
    `HakimiBondsChallenge.cap,
    `HakimiBondsChallenge.maximum_capped,
    `HakimiBondsChallenge.mark_count,
    `HakimiBondsChallenge.exclusions,
    `HakimiBondsChallenge.small_shores,
    `HakimiBondsChallenge.lower_deficit]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`HakimiBonds).isPrefixOf mod then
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
