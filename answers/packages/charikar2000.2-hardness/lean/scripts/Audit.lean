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
  [("Lemma 2.1", ``DisjointDensity.regular),
   ("Lemma 2.2", ``DisjointDensity.deficit),
   ("Lemma 2.3", ``DisjointDensity.blocks),
   ("Lemma 2.4", ``DisjointDensity.cost),
   ("Theorem 2.5", ``DisjointDensity.reduction),
   ("Lemma 2.6", ``DisjointDensity.squared),
   ("Theorem 2.7", ``DisjointDensity.maxCut),
   ("Lemma 2.8", ``DisjointDensity.sampleCounts),
   ("Theorem 2.9", ``DisjointDensity.scaling),
   ("Lemma 2.10", ``DisjointDensity.cliqueLoss),
   ("Theorem 2.11", ``DisjointDensity.cliqueThreshold),
   ("Theorem 2.12", ``DisjointDensity.subcubic),
   ("Lemma 2.13", ``DisjointDensity.rowConstruction),
   ("Lemma 2.14", ``DisjointDensity.rowRound),
   ("Theorem 2.15", ``DisjointDensity.rowGap),
   ("Theorem 2.16", ``DisjointDensity.fixedDegree),
   ("Lemma 3.1", ``DisjointDensity.roundCut),
   ("Lemma 3.2", ``DisjointDensity.completion),
   ("Lemma 3.3", ``DisjointDensity.coefficient),
   ("Lemma 3.4", ``DisjointDensity.calibration),
   ("Theorem 3.5", ``DisjointDensity.transfer),
   ("Lemma 3.6", ``DisjointDensity.attainment),
   ("Lemma 3.7", ``DisjointDensity.triangle),
   ("Theorem 3.8", ``DisjointDensity.dartProfile),
   ("Lemma 4.1", ``DisjointDensity.robust),
   ("Lemma 4.2", ``DisjointDensity.replacement),
   ("Lemma 4.3", ``DisjointDensity.incidence),
   ("Lemma 4.4", ``DisjointDensity.simplicity),
   ("Theorem 4.5", ``DisjointDensity.fiberError),
   ("Lemma 4.6", ``DisjointDensity.inflation),
   ("Lemma 4.7", ``DisjointDensity.blockCut),
   ("Theorem 4.8", ``DisjointDensity.transferGap),
   ("Theorem 4.9", ``DisjointDensity.graphGap),
   ("Lemma 5.1", ``DisjointDensity.parity),
   ("Lemma 5.2", ``DisjointDensity.ratios),
   ("Lemma 6.1", ``DisjointDensity.mixBound),
   ("Theorem 6.2", ``DisjointDensity.overlap),
   ("Lemma 6.3", ``DisjointDensity.enlarge),
   ("Lemma 6.4", ``DisjointDensity.coreLift),
   ("Theorem 6.5", ``DisjointDensity.coreBound),
   ("Lemma 6.6", ``DisjointDensity.capDeficit),
   ("Theorem 6.7", ``DisjointDensity.portCut),
   ("Lemma 7.1", ``DisjointDensity.angle),
   ("Lemma 7.2", ``DisjointDensity.oneLevel),
   ("Lemma 7.3", ``DisjointDensity.curve),
   ("Theorem 7.4", ``DisjointDensity.arcScore),
   ("Lemma 7.5", ``DisjointDensity.certificate),
   ("Lemma 7.6", ``DisjointDensity.penalty),
   ("Lemma 7.7", ``DisjointDensity.trial),
   ("Lemma 7.8", ``DisjointDensity.conditional)]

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
