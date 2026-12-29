module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all StarGap.Atom
import all StarGap.Bounds
import all StarGap.Compare
import all StarGap.Contacts
import all StarGap.Cycle
import all StarGap.Defs
import all StarGap.Gap
import all StarGap.Marked
import all StarGap.Pairs
import all StarGap.PathLaw
import all StarGap.Product
import all StarGap.Quantitative
import all StarGap.Reach
import all StarGap.Second
import all StarGap.Signed
import all StarGap.SixLocal
import all StarGap.SixSwitch
import all StarGap.Square
import all StarGap.Stars
import all StarGap.Terminals
import all StarGap.Thinning
import all StarGap.Three
import all StarGap.Solution

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Parity atom bound", ``StarGap.atoms),
   ("Parity cylinders", ``StarGap.cylinder),
   ("Parity connection", ``StarGap.ports),
   ("Parity comparison", ``StarGap.localBound),
   ("Parity averaging", ``StarGap.comparison),
   ("Parity pair estimate", ``StarGap.cylinders),
   ("Parity normalization", ``StarGap.overlap),
   ("Nonnegative mixture", ``StarGap.mixture),
   ("Nonnegative transfer", ``StarGap.threshold),
   ("Independent opening probability", ``StarGap.atomCylinder),
   ("Lemma 5", ``StarGap.starGram),
   ("Lemma 6, equation (5)", ``StarGap.starDelta),
   ("Lemma 7", ``StarGap.signedTransfer),
   ("Proposition 8", ``StarGap.squareGap),
   ("Source and exit sampling", ``StarGap.restoreTerminals),
   ("Equation (11)", ``StarGap.cayleyGap),
   ("Finite-region tail test", ``StarGap.cayleyTailGap),
   ("Thinning to pairs", ``StarGap.thinTrace),
   ("Infinite-range crossings", ``StarGap.pathCrosses),
   ("Thresholds on bipartite abelian graphs", ``StarGap.criticalGap),
   ("Theorem 1, strict lower bound", ``StarGap.latticeGap),
   ("Lemma 6, equation (6)", ``StarGap.starLoss),
   ("Lemma 6, equation (7)", ``StarGap.constantDelta),
   ("Equation (15)", ``StarGap.linkedDelta),
   ("Lemma 10, counting step", ``StarGap.squareMass),
   ("Conditional path moments", ``StarGap.conditionalProduct),
   ("Block and bridge law", ``StarGap.blockLaw_total),
   ("Equation (20), finite horizon", ``StarGap.contactExpansion),
   ("Transition summation", ``StarGap.rowSeries),
   ("Theorem 3, finite moment estimate", ``StarGap.blockMoment),
   ("Transition contraction", ``StarGap.rowContraction),
   ("Cycle cancellation", ``StarGap.parityCover),
   ("Isolated cycle variation", ``StarGap.cycleVariation),
   ("Lemma 6, product cost", ``StarGap.pairIncrease),
   ("Ordered repair cost", ``StarGap.localRepair),
   ("Six-port comparison", ``StarGap.sixSwitch),
   ("Proposition 9, finite regions", ``StarGap.threeSigned),
   ("Proposition 9, EIT bound", ``StarGap.threeGap)]

meta def solutionResults : List Name :=
  [``StarGapChallenge.atoms,
   ``StarGapChallenge.cylinder,
   ``StarGapChallenge.ports,
   ``StarGapChallenge.localBound,
   ``StarGapChallenge.comparison,
   ``StarGapChallenge.cylinders,
   ``StarGapChallenge.overlap,
   ``StarGapChallenge.mixture,
   ``StarGapChallenge.threshold,
   ``StarGapChallenge.atomCylinder,
   ``StarGapChallenge.starGram,
   ``StarGapChallenge.starDelta,
   ``StarGapChallenge.signedTransfer,
   ``StarGapChallenge.squareGap,
   ``StarGapChallenge.restoreTerminals,
   ``StarGapChallenge.cayleyGap,
   ``StarGapChallenge.cayleyTailGap,
   ``StarGapChallenge.thinTrace,
   ``StarGapChallenge.pathCrosses,
   ``StarGapChallenge.criticalGap,
   ``StarGapChallenge.latticeGap,
   ``StarGapChallenge.starLoss,
   ``StarGapChallenge.constantDelta,
   ``StarGapChallenge.linkedDelta,
   ``StarGapChallenge.squareMass,
   ``StarGapChallenge.conditionalProduct,
   ``StarGapChallenge.blockLaw_total,
   ``StarGapChallenge.contactExpansion,
   ``StarGapChallenge.rowSeries,
   ``StarGapChallenge.blockMoment,
   ``StarGapChallenge.rowContraction,
   ``StarGapChallenge.parityCover,
   ``StarGapChallenge.cycleVariation,
   ``StarGapChallenge.pairIncrease,
   ``StarGapChallenge.localRepair,
   ``StarGapChallenge.sixSwitch,
   ``StarGapChallenge.threeSigned,
   ``StarGapChallenge.threeGap]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`StarGap).isPrefixOf m && m != `StarGap.Challenge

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
