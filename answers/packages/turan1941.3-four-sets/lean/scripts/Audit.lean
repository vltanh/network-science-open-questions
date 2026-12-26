module

public meta import Lean.Elab.Command
import all FourSets.Basic
import all FourSets.Components
import all FourSets.Defs
import all FourSets.Full
import all FourSets.Incidences
import all FourSets.Large
import all FourSets.Main
import all FourSets.Neighbors
import all FourSets.Nine
import all FourSets.Packing
import all FourSets.Peeling
import all FourSets.Requests
import all FourSets.Subcubic
import all FourSets.Swap
import all FourSets.Three
import all FourSets.Tiles
import all FourSets.Upper
import all FourSets.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `FourSetsChallenge.transversal_iff,
    `FourSetsChallenge.upper,
    `FourSetsChallenge.equality_piece,
    `FourSetsChallenge.requests,
    `FourSetsChallenge.chvatal_mcdiarmid,
    `FourSetsChallenge.henning_lowenstein,
    `FourSetsChallenge.lower,
    `FourSetsChallenge.exact_value]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FourSets).isPrefixOf mod then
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
