module

public meta import Lean.Elab.Command
import all VirialSigns.Bounds
import all VirialSigns.Caps
import all VirialSigns.Chords
import all VirialSigns.Clique
import all VirialSigns.Cover
import all VirialSigns.Defs
import all VirialSigns.Diagonal
import all VirialSigns.Layer
import all VirialSigns.Mayer
import all VirialSigns.Results
import all VirialSigns.Series
import all VirialSigns.Signs
import all VirialSigns.Soft
import all VirialSigns.Spokes
import all VirialSigns.Triangle
import all VirialSigns.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `VirialSignsChallenge.spoke_image,
    `VirialSignsChallenge.leaf_sum,
    `VirialSignsChallenge.block_sum,
    `VirialSignsChallenge.triangle_bounds,
    `VirialSignsChallenge.clique_lower,
    `VirialSignsChallenge.chord_ratio,
    `VirialSignsChallenge.cap_bound,
    `VirialSignsChallenge.exterior_gap,
    `VirialSignsChallenge.coupled_integrals,
    `VirialSignsChallenge.cancellation,
    `VirialSignsChallenge.virial_signs,
    `VirialSignsChallenge.renewal_supermultiplicative,
    `VirialSignsChallenge.renewal_lower,
    `VirialSignsChallenge.renewal_iff,
    `VirialSignsChallenge.weights,
    `VirialSignsChallenge.layer_bounds,
    `VirialSignsChallenge.layer_recurrence,
    `VirialSignsChallenge.mayer_from_diagonal,
    `VirialSignsChallenge.bond_cover,
    `VirialSignsChallenge.cover_dual,
    `VirialSignsChallenge.stable,
    `VirialSignsChallenge.spectral_tail,
    `VirialSignsChallenge.soft_transition]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`VirialSigns).isPrefixOf mod then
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
