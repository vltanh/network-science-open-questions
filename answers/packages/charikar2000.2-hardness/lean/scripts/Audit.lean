module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all DisjointDensity.ArcRounding
import all DisjointDensity.Arithmetic
import all DisjointDensity.Blocks
import all DisjointDensity.Bounds
import all DisjointDensity.Capped
import all DisjointDensity.Certificate
import all DisjointDensity.Cliques
import all DisjointDensity.Constants
import all DisjointDensity.Core
import all DisjointDensity.Darts
import all DisjointDensity.Defs
import all DisjointDensity.FixedDegree
import all DisjointDensity.Hyperplane
import all DisjointDensity.Inflate
import all DisjointDensity.Inherit
import all DisjointDensity.Kernel
import all DisjointDensity.Lift
import all DisjointDensity.Mixing
import all DisjointDensity.Overlap
import all DisjointDensity.Plane
import all DisjointDensity.Projection
import all DisjointDensity.Realization
import all DisjointDensity.Reduction
import all DisjointDensity.Round
import all DisjointDensity.RowCycle
import all DisjointDensity.RowMatch
import all DisjointDensity.Rows
import all DisjointDensity.Sampling
import all DisjointDensity.Scaling
import all DisjointDensity.Selection
import all DisjointDensity.Solution
import all DisjointDensity.Structure
import all DisjointDensity.Subcubic
import all DisjointDensity.Threshold
import all DisjointDensity.Transference

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Lemma 1", ``DisjointDensity.regular),
   ("Lemma 2", ``DisjointDensity.deficit),
   ("Lemma 3", ``DisjointDensity.blocks),
   ("Lemma 4", ``DisjointDensity.cost),
   ("Theorem 5", ``DisjointDensity.reduction),
   ("Lemma 6", ``DisjointDensity.squared),
   ("Theorem 7", ``DisjointDensity.maxCut),
   ("Lemma 15", ``DisjointDensity.sampleCounts),
   ("Theorem 16", ``DisjointDensity.scaling),
   ("Lemma 8", ``DisjointDensity.cliqueLoss),
   ("Theorem 9", ``DisjointDensity.cliqueThreshold),
   ("Theorem 10", ``DisjointDensity.subcubic),
   ("Lemma 11", ``DisjointDensity.rowConstruction),
   ("Lemma 12", ``DisjointDensity.rowRound),
   ("Theorem 13", ``DisjointDensity.rowGap),
   ("Theorem 14", ``DisjointDensity.fixedDegree),
   ("Lemma 17", ``DisjointDensity.roundCut),
   ("Lemma 18", ``DisjointDensity.completion),
   ("Lemma 19", ``DisjointDensity.coefficient),
   ("Lemma 20", ``DisjointDensity.calibration),
   ("Theorem 21", ``DisjointDensity.transfer),
   ("Lemma 22", ``DisjointDensity.attainment),
   ("Lemma 23", ``DisjointDensity.triangle),
   ("Theorem 24", ``DisjointDensity.dartProfile),
   ("Lemma 25", ``DisjointDensity.robust),
   ("Lemma 26", ``DisjointDensity.replacement),
   ("Lemma 27", ``DisjointDensity.incidence),
   ("Lemma 28", ``DisjointDensity.simplicity),
   ("Theorem 29", ``DisjointDensity.fiberError),
   ("Lemma 30", ``DisjointDensity.inflation),
   ("Lemma 31", ``DisjointDensity.blockCut),
   ("Theorem 32", ``DisjointDensity.transferGap),
   ("Theorem 33", ``DisjointDensity.graphGap),
   ("Lemma 34", ``DisjointDensity.parity),
   ("Lemma 35", ``DisjointDensity.ratios),
   ("Lemma 36", ``DisjointDensity.mixBound),
   ("Theorem 37", ``DisjointDensity.overlap),
   ("Lemma 38", ``DisjointDensity.enlarge),
   ("Lemma 39", ``DisjointDensity.coreLift),
   ("Theorem 40", ``DisjointDensity.coreBound),
   ("Lemma 41", ``DisjointDensity.capDeficit),
   ("Theorem 42", ``DisjointDensity.portCut),
   ("Lemma 43", ``DisjointDensity.angle),
   ("Lemma 44", ``DisjointDensity.oneLevel),
   ("Lemma 45", ``DisjointDensity.curve),
   ("Theorem 46", ``DisjointDensity.arcScore),
   ("Lemma 47", ``DisjointDensity.certificate),
   ("Lemma 48", ``DisjointDensity.penalty),
   ("Lemma 49", ``DisjointDensity.trial),
   ("Lemma 50", ``DisjointDensity.conditional)]

meta def solutionResults : List Name :=
  [``DisjointDensityChallenge.regular,
   ``DisjointDensityChallenge.deficit,
   ``DisjointDensityChallenge.blocks,
   ``DisjointDensityChallenge.cost,
   ``DisjointDensityChallenge.reduction,
   ``DisjointDensityChallenge.squared,
   ``DisjointDensityChallenge.maxCut,
   ``DisjointDensityChallenge.sampleCounts,
   ``DisjointDensityChallenge.scaling,
   ``DisjointDensityChallenge.cliqueLoss,
   ``DisjointDensityChallenge.cliqueThreshold,
   ``DisjointDensityChallenge.subcubic,
   ``DisjointDensityChallenge.rowConstruction,
   ``DisjointDensityChallenge.rowRound,
   ``DisjointDensityChallenge.rowGap,
   ``DisjointDensityChallenge.fixedDegree,
   ``DisjointDensityChallenge.roundCut,
   ``DisjointDensityChallenge.completion,
   ``DisjointDensityChallenge.coefficient,
   ``DisjointDensityChallenge.calibration,
   ``DisjointDensityChallenge.transfer,
   ``DisjointDensityChallenge.attainment,
   ``DisjointDensityChallenge.triangle,
   ``DisjointDensityChallenge.dartProfile,
   ``DisjointDensityChallenge.robust,
   ``DisjointDensityChallenge.replacement,
   ``DisjointDensityChallenge.incidence,
   ``DisjointDensityChallenge.simplicity,
   ``DisjointDensityChallenge.fiberError,
   ``DisjointDensityChallenge.inflation,
   ``DisjointDensityChallenge.blockCut,
   ``DisjointDensityChallenge.transferGap,
   ``DisjointDensityChallenge.graphGap,
   ``DisjointDensityChallenge.parity,
   ``DisjointDensityChallenge.ratios,
   ``DisjointDensityChallenge.mixBound,
   ``DisjointDensityChallenge.overlap,
   ``DisjointDensityChallenge.enlarge,
   ``DisjointDensityChallenge.coreLift,
   ``DisjointDensityChallenge.coreBound,
   ``DisjointDensityChallenge.capDeficit,
   ``DisjointDensityChallenge.portCut,
   ``DisjointDensityChallenge.angle,
   ``DisjointDensityChallenge.oneLevel,
   ``DisjointDensityChallenge.curve,
   ``DisjointDensityChallenge.arcScore,
   ``DisjointDensityChallenge.certificate,
   ``DisjointDensityChallenge.penalty,
   ``DisjointDensityChallenge.trial,
   ``DisjointDensityChallenge.conditional]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`DisjointDensity).isPrefixOf m && m != `DisjointDensity.Challenge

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
