module

public meta import Lean.Elab.Command
import all UnlabelledBlocks.Chains
import all UnlabelledBlocks.Counts
import all UnlabelledBlocks.Cuts
import all UnlabelledBlocks.Cycles
import all UnlabelledBlocks.Defs
import all UnlabelledBlocks.Orbits
import all UnlabelledBlocks.Order
import all UnlabelledBlocks.Pairs
import all UnlabelledBlocks.Protected
import all UnlabelledBlocks.Ratios
import all UnlabelledBlocks.Sieve
import all UnlabelledBlocks.Tilt
import all UnlabelledBlocks.Transfer
import all UnlabelledBlocks.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `UnlabelledBlocksChallenge.survives_iff,
    `UnlabelledBlocksChallenge.count_by_orbit_products,
    `UnlabelledBlocksChallenge.fixed_subset,
    `UnlabelledBlocksChallenge.outside_support,
    `UnlabelledBlocksChallenge.single_orbit_bound,
    `UnlabelledBlocksChallenge.external_mass,
    `UnlabelledBlocksChallenge.choose_shift,
    `UnlabelledBlocksChallenge.labelled_step,
    `UnlabelledBlocksChallenge.protected_bound,
    `UnlabelledBlocksChallenge.chain_deficit,
    `UnlabelledBlocksChallenge.equal_chain_window,
    `UnlabelledBlocksChallenge.size_transfer,
    `UnlabelledBlocksChallenge.order_ratio]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`UnlabelledBlocks).isPrefixOf mod then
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
