module

public meta import Lean.Elab.Command
import all BinaryRoots.Defs
import all BinaryRoots.Dimension
import all BinaryRoots.Frame
import all BinaryRoots.Linear
import all BinaryRoots.Plane
import all BinaryRoots.Powers
import all BinaryRoots.Signs
import all BinaryRoots.Split
import all BinaryRoots.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `BinaryRootsChallenge.probe_action,
    `BinaryRootsChallenge.power_unique,
    `BinaryRootsChallenge.excess_nonnegative,
    `BinaryRootsChallenge.tight_square,
    `BinaryRootsChallenge.unique_split,
    `BinaryRootsChallenge.forced_symmetry,
    `BinaryRootsChallenge.uniqueness_reduction,
    `BinaryRootsChallenge.root_constraints,
    `BinaryRootsChallenge.count_roots,
    `BinaryRootsChallenge.constraints_range,
    `BinaryRootsChallenge.dimension_bound,
    `BinaryRootsChallenge.defect_bound,
    `BinaryRootsChallenge.recover_difference,
    `BinaryRootsChallenge.diagonal_test,
    `BinaryRootsChallenge.residual_line,
    `BinaryRootsChallenge.plane_test,
    `BinaryRootsChallenge.residual_plane,
    `BinaryRootsChallenge.spectral_test]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`BinaryRoots).isPrefixOf mod then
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
