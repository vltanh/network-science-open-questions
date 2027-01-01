module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all Pendant.AllDegrees
import all Pendant.AllUpper
import all Pendant.Attachment
import all Pendant.Averaged
import all Pendant.Blocked
import all Pendant.Center
import all Pendant.Chains
import all Pendant.Comparison
import all Pendant.Concentration
import all Pendant.Count
import all Pendant.Cut
import all Pendant.Defs
import all Pendant.Dense
import all Pendant.Failure
import all Pendant.Fiber
import all Pendant.Finite
import all Pendant.High
import all Pendant.Incidence
import all Pendant.Lift
import all Pendant.Linear
import all Pendant.Moment
import all Pendant.MoveSums
import all Pendant.Octopus
import all Pendant.OctopusOverlap
import all Pendant.OctopusPair
import all Pendant.OctopusSum
import all Pendant.OctopusSwap
import all Pendant.OneBody
import all Pendant.Projection
import all Pendant.Proposal
import all Pendant.RayleighGap
import all Pendant.Refinement
import all Pendant.Restriction
import all Pendant.Scalar
import all Pendant.Schur
import all Pendant.Sharp
import all Pendant.Slices
import all Pendant.Solution
import all Pendant.Tag
import all Pendant.Tensor
import all Pendant.Transfer
import all Pendant.Transition
import all Pendant.Vacancy
import all Pendant.Walk
import all Pendant.Weighted
import all Pendant.WeightedCut

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Theorem 11", ``Pendant.transfer),
   ("Lemma 1", ``Pendant.cliqueIdentity),
   ("Theorem 2", ``Pendant.fastWalk),
   ("Lemma 3", ``Pendant.layers),
   ("Lemma 4", ``Pendant.massBound),
   ("Lemma 5", ``Pendant.cutValue),
   ("Theorem 6", ``Pendant.slowExclusion),
   ("Theorem 7", ``Pendant.obstruction),
   ("Theorem 8", ``Pendant.noUniversal),
   ("Lemma 12", ``Pendant.fiber),
   ("Lemma 13", ``Pendant.recenter),
   ("Theorem 14", ``Pendant.moment),
   ("Lemma 9", ``Pendant.attachmentControls),
   ("Corollary 10", ``Pendant.graphFailure),
   ("Lemma 15", ``Pendant.occupation),
   ("Lemma 16", ``Pendant.refinedMoment),
   ("Theorem 17", ``Pendant.meanComparison),
   ("Theorem 18", ``Pendant.refinedComparison),
   ("Corollary 19", ``Pendant.regularComparison),
   ("Lemma 20", ``Pendant.blocked),
   ("Lemma 21", ``Pendant.projection),
   ("Lemma 22", ``Pendant.projectionBound),
   ("Lemma 23", ``Pendant.scalar),
   ("Lemma 24", ``Pendant.concentration),
   ("Lemma 25", ``Pendant.highMass),
   ("Theorem 26", ``Pendant.finiteComparison),
   ("Corollary 27", ``Pendant.quantitative),
   ("Corollary 28", ``Pendant.uniformComparison),
   ("Theorem 29", ``Pendant.sharp),
   ("Lemma 38", ``Pendant.octopus),
   ("Lemma 39", ``Pendant.additiveLift),
   ("Lemma 40", ``Pendant.reduction),
   ("Theorem 41", ``Pendant.weightedComparison),
   ("Lemma 30", ``Pendant.oneBody),
   ("Lemma 31", ``Pendant.tensor),
   ("Lemma 32", ``Pendant.slices),
   ("Lemma 33", ``Pendant.averaged),
   ("Theorem 34", ``Pendant.denseComparison),
   ("Lemma 35", ``Pendant.weightedCut),
   ("Theorem 36", ``Pendant.sharpBounds),
   ("Theorem 37", ``Pendant.sharpAll),
   ("Theorem 42", ``Pendant.chains),
   ("Corollary 43", ``Pendant.spectralFailure),
   ("Corollary 44", ``Pendant.spectralFactor)]

meta def solutionResults : List Name :=
  [``PendantChallenge.transfer,
   ``PendantChallenge.cliqueIdentity,
   ``PendantChallenge.fastWalk,
   ``PendantChallenge.layers,
   ``PendantChallenge.massBound,
   ``PendantChallenge.cutValue,
   ``PendantChallenge.slowExclusion,
   ``PendantChallenge.obstruction,
   ``PendantChallenge.noUniversal,
   ``PendantChallenge.fiber,
   ``PendantChallenge.recenter,
   ``PendantChallenge.moment,
   ``PendantChallenge.attachmentControls,
   ``PendantChallenge.graphFailure,
   ``PendantChallenge.occupation,
   ``PendantChallenge.refinedMoment,
   ``PendantChallenge.meanComparison,
   ``PendantChallenge.refinedComparison,
   ``PendantChallenge.regularComparison,
   ``PendantChallenge.blocked,
   ``PendantChallenge.projection,
   ``PendantChallenge.projectionBound,
   ``PendantChallenge.scalar,
   ``PendantChallenge.concentration,
   ``PendantChallenge.highMass,
   ``PendantChallenge.finiteComparison,
   ``PendantChallenge.quantitative,
   ``PendantChallenge.uniformComparison,
   ``PendantChallenge.sharp,
   ``PendantChallenge.octopus,
   ``PendantChallenge.additiveLift,
   ``PendantChallenge.reduction,
   ``PendantChallenge.weightedComparison,
   ``PendantChallenge.oneBody,
   ``PendantChallenge.tensor,
   ``PendantChallenge.slices,
   ``PendantChallenge.averaged,
   ``PendantChallenge.denseComparison,
   ``PendantChallenge.weightedCut,
   ``PendantChallenge.sharpBounds,
   ``PendantChallenge.sharpAll,
   ``PendantChallenge.chains,
   ``PendantChallenge.spectralFailure,
   ``PendantChallenge.spectralFactor]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`Pendant).isPrefixOf m && m != `Pendant.Challenge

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
        | none => (usedConstants env c).filter library.contains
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
