module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all DiameterThree.Axes
import all DiameterThree.Charge
import all DiameterThree.Core
import all DiameterThree.CoreLimit
import all DiameterThree.Cube
import all DiameterThree.Defect
import all DiameterThree.Defs
import all DiameterThree.Envelope
import all DiameterThree.Kernel
import all DiameterThree.Leverage
import all DiameterThree.Lift
import all DiameterThree.LocalTrace
import all DiameterThree.LogBound
import all DiameterThree.Mixed
import all DiameterThree.Optimum
import all DiameterThree.Padded
import all DiameterThree.Paths
import all DiameterThree.Prescribed
import all DiameterThree.Product
import all DiameterThree.Projection
import all DiameterThree.Reach
import all DiameterThree.Refute
import all DiameterThree.Reps
import all DiameterThree.Robust
import all DiameterThree.RobustCost
import all DiameterThree.RobustCover
import all DiameterThree.RobustRetain
import all DiameterThree.RobustSpectral
import all DiameterThree.Saturate
import all DiameterThree.Saving
import all DiameterThree.SavingBounds
import all DiameterThree.SavingCube
import all DiameterThree.Shifted
import all DiameterThree.Solution
import all DiameterThree.SpectralWeights
import all DiameterThree.Subdivision
import all DiameterThree.Transfer
import all DiameterThree.Upper
import all DiameterThree.Weights

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) :=
  [("Cames van Batenburg and Korsky", ``MooreBound.DegreeDiameter.theorem_1_1_from_proposition_3_1)]

meta def paperResults : List (String × Name) :=
  [("Lemma 1", ``DiameterThree.spokesTransfer),
   ("Theorem 2", ``DiameterThree.connectedTransfer),
   ("Theorem 3", ``DiameterThree.connectedCube),
   ("Theorem A", ``DiameterThree.mooreBound),
   ("Theorem E", ``DiameterThree.excessBound),
   ("Equation (1)", ``DiameterThree.extremal),
   ("Theorem B", ``DiameterThree.uniformAsymptotic),
   ("Corollary 4", ``DiameterThree.quadraticImpossible),
   ("Lemma 5", ``DiameterThree.select),
   ("Lemma 6", ``DiameterThree.weighted),
   ("Lemma 7", ``DiameterThree.coverage),
   ("Theorem 8", ``DiameterThree.upper),
   ("Lemma 9", ``DiameterThree.smallSet),
   ("Lemma 10", ``DiameterThree.lift),
   ("Theorem 11", ``DiameterThree.cube),
   ("Theorem 12", ``DiameterThree.refutation),
   ("Theorem 13", ``DiameterThree.transfer),
   ("Main theorem", ``DiameterThree.cubicSaving),
   ("Theorem F", ``DiameterThree.robustMoore),
   ("Theorem G", ``DiameterThree.savingDefect),
   ("Equation (2)", ``DiameterThree.mooreCost),
   ("Theorem C", ``DiameterThree.prescribedOrder),
   ("Theorem D", ``DiameterThree.exactCriterion)]

meta def solutionResults : List Name :=
  [``DiameterThreeChallenge.select,
   ``DiameterThreeChallenge.weighted,
   ``DiameterThreeChallenge.coverage,
   ``DiameterThreeChallenge.upper,
   ``DiameterThreeChallenge.smallSet,
   ``DiameterThreeChallenge.lift,
   ``DiameterThreeChallenge.cube,
   ``DiameterThreeChallenge.refutation,
   ``DiameterThreeChallenge.transfer,
   ``DiameterThreeChallenge.mooreBound,
   ``DiameterThreeChallenge.excessBound,
   ``DiameterThreeChallenge.spokesTransfer,
   ``DiameterThreeChallenge.connectedTransfer,
   ``DiameterThreeChallenge.connectedCube,
   ``DiameterThreeChallenge.extremal,
   ``DiameterThreeChallenge.uniformAsymptotic,
   ``DiameterThreeChallenge.quadraticImpossible,
   ``DiameterThreeChallenge.cubicSaving,
   ``DiameterThreeChallenge.robustMoore,
   ``DiameterThreeChallenge.savingDefect,
   ``DiameterThreeChallenge.mooreCost,
   ``DiameterThreeChallenge.prescribedOrder,
   ``DiameterThreeChallenge.exactCriterion]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`DiameterThree).isPrefixOf m && m != `DiameterThree.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter fun n => library.contains n || externals.contains n
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "None" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
