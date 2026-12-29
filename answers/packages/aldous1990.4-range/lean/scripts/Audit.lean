module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all RangeTail.Bridge
import all RangeTail.Certificate
import all RangeTail.Concave
import all RangeTail.Cycle
import all RangeTail.Defs
import all RangeTail.Delayed
import all RangeTail.Entropy
import all RangeTail.FastCover
import all RangeTail.FastTilt
import all RangeTail.Flow
import all RangeTail.Forecast
import all RangeTail.Forward
import all RangeTail.Independent
import all RangeTail.Marks
import all RangeTail.Poisson
import all RangeTail.Potential
import all RangeTail.Product
import all RangeTail.Profile
import all RangeTail.Range
import all RangeTail.Rare
import all RangeTail.Relative
import all RangeTail.Reverse
import all RangeTail.Rigidity
import all RangeTail.Rounding
import all RangeTail.Stability
import all RangeTail.Scales
import all RangeTail.Sharp
import all RangeTail.Solution
import all RangeTail.Starts
import all RangeTail.Stop
import all RangeTail.Tail
import all RangeTail.Tangent
import all RangeTail.Test
import all RangeTail.Thin
import all RangeTail.Walk
import all RangeTail.WordLaw
import all RangeTail.Words

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Theorem 1", ``RangeTail.poissonTangent),
   ("Corollary 10", ``RangeTail.commonCap),
   ("Proposition 11", ``RangeTail.relativeCaps),
   ("Theorem 17", ``RangeTail.concaveRange),
   ("Theorem 12", ``RangeTail.aldous),
   ("Corollary 13", ``RangeTail.dominatedRange),
   ("Corollary 14", ``RangeTail.symmetricRange),
   ("Corollary 15", ``RangeTail.graphRange),
   ("Proposition 21", ``RangeTail.iidLowerTail),
   ("Proposition 16", ``RangeTail.rareStart),
   ("Theorem 18", ``RangeTail.poissonComparison),
   ("Theorem 19", ``RangeTail.rewardUpper),
   ("Theorem 20", ``RangeTail.iidRewardLower),
   ("Lemma 2", ``RangeTail.delayed_tail),
   ("Lemma 3", ``RangeTail.charge_sum),
   ("Lemma 4", ``RangeTail.Forecast.reverse_identity),
   ("Lemma 5", ``RangeTail.potential),
   ("Lemma 6", ``RangeTail.budget_cover),
   ("Lemma 7", ``RangeTail.cover_bound),
   ("Lemma 8", ``RangeTail.scales),
   ("Lemma 9", ``RangeTail.gap_large),
   ("Theorem 22", ``RangeTail.targetCover),
   ("Corollary 23", ``RangeTail.fastestCover),
   ("Corollary 24", ``RangeTail.graphCover),
   ("Proposition 25", ``RangeTail.cycleCover),
   ("Theorem 26", ``RangeTail.coverStability),
   ("Corollary 27", ``RangeTail.coverRigidity),
   ("Word probabilities", ``RangeTail.wordWalk),
   ("Initial state", ``RangeTail.aldousStart),
   ("Uniform stationary law", ``RangeTail.aldousSymmetric),
   ("Concave decomposition", ``RangeTail.capDecomposition)]

meta def solutionResults : List Name :=
  [``RangeTailChallenge.concentration,
   ``RangeTailChallenge.mass_charge,
   ``RangeTailChallenge.choose_scale,
   ``RangeTailChallenge.weight_power,
   ``RangeTailChallenge.survival,
   ``RangeTailChallenge.profile_le,
   ``RangeTailChallenge.thinning,
   ``RangeTailChallenge.sparse_test,
   ``RangeTailChallenge.certificate,
   ``RangeTailChallenge.poissonTangent,
   ``RangeTailChallenge.commonCap,
   ``RangeTailChallenge.aldous,
   ``RangeTailChallenge.dominatedRange,
   ``RangeTailChallenge.symmetricRange,
   ``RangeTailChallenge.graphRange,
   ``RangeTailChallenge.iidLowerTail,
   ``RangeTailChallenge.rareStart,
   ``RangeTailChallenge.poissonComparison,
   ``RangeTailChallenge.rewardUpper,
   ``RangeTailChallenge.wordWalk,
   ``RangeTailChallenge.aldousStart,
   ``RangeTailChallenge.aldousSymmetric,
   ``RangeTailChallenge.iidRewardLower,
   ``RangeTailChallenge.capDecomposition,
   ``RangeTailChallenge.relativeCaps,
   ``RangeTailChallenge.concaveRange,
   ``RangeTailChallenge.delayed_tail,
   ``RangeTailChallenge.charge_sum,
   ``RangeTailChallenge.reverse_identity,
   ``RangeTailChallenge.potential,
   ``RangeTailChallenge.budget_cover,
   ``RangeTailChallenge.cover_bound,
   ``RangeTailChallenge.scales,
   ``RangeTailChallenge.gap_large,
   ``RangeTailChallenge.targetCover,
   ``RangeTailChallenge.fastestCover,
   ``RangeTailChallenge.graphCover,
   ``RangeTailChallenge.cycleCover,
   ``RangeTailChallenge.coverStability,
   ``RangeTailChallenge.coverRigidity]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`RangeTail).isPrefixOf m && m != `RangeTail.Challenge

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
