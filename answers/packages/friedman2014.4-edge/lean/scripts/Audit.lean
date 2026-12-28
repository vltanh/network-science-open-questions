module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all HashimotoEdge.Continuation
import all HashimotoEdge.Defs
import all HashimotoEdge.Extremal
import all HashimotoEdge.Main
import all HashimotoEdge.Parity
import all HashimotoEdge.Propagation
import all HashimotoEdge.Roots
import all HashimotoEdge.Series
import all HashimotoEdge.Solution

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Lemma 1", ``HashimotoEdge.strong),
   ("Lemma 2", ``HashimotoEdge.positions),
   ("Lemma 3", ``HashimotoEdge.residual),
   ("Lemma 4", ``HashimotoEdge.parity),
   ("Lemma 5", ``HashimotoEdge.pairedSeries),
   ("Lemma 6", ``HashimotoEdge.budget),
   ("Lemma 7", ``HashimotoEdge.portPairs),
   ("Lemma 8", ``HashimotoEdge.factors),
   ("Lemma 9", ``HashimotoEdge.marked),
   ("Lemma 10", ``HashimotoEdge.cancellation),
   ("Lemma 11", ``HashimotoEdge.firstLap),
   ("Lemma 12", ``HashimotoEdge.oddSum),
   ("Lemma 13", ``HashimotoEdge.boundary),
   ("Lemma 14", ``HashimotoEdge.reality),
   ("Lemma 15", ``HashimotoEdge.compactification),
   ("Lemma 16", ``HashimotoEdge.geometricTail),
   ("Lemma 17", ``HashimotoEdge.errorSeries),
   ("Lemma 18", ``HashimotoEdge.termSeries),
   ("Lemma 19", ``HashimotoEdge.clearing),
   ("Theorem 20", ``HashimotoEdge.finitePoles),
   ("Lemma 21", ``HashimotoEdge.exclude),
   ("Lemma 22", ``HashimotoEdge.cascade),
   ("Theorem 23", ``HashimotoEdge.obstruction)]

meta def solutionResults : List Name :=
  [``HashimotoEdgeChallenge.reality,
   ``HashimotoEdgeChallenge.compactification,
   ``HashimotoEdgeChallenge.geometricTail,
   ``HashimotoEdgeChallenge.errorSeries,
   ``HashimotoEdgeChallenge.termSeries,
   ``HashimotoEdgeChallenge.clearing,
   ``HashimotoEdgeChallenge.finitePoles,
   ``HashimotoEdgeChallenge.exclude,
   ``HashimotoEdgeChallenge.cascade,
   ``HashimotoEdgeChallenge.strong,
   ``HashimotoEdgeChallenge.positions,
   ``HashimotoEdgeChallenge.residual,
   ``HashimotoEdgeChallenge.parity,
   ``HashimotoEdgeChallenge.pairedSeries,
   ``HashimotoEdgeChallenge.budget,
   ``HashimotoEdgeChallenge.portPairs,
   ``HashimotoEdgeChallenge.factors,
   ``HashimotoEdgeChallenge.marked,
   ``HashimotoEdgeChallenge.cancellation,
   ``HashimotoEdgeChallenge.firstLap,
   ``HashimotoEdgeChallenge.oddSum,
   ``HashimotoEdgeChallenge.boundary,
   ``HashimotoEdgeChallenge.obstruction]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`HashimotoEdge).isPrefixOf m && m != `HashimotoEdge.Challenge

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
