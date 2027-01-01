module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all Broom.Attainment
import all Broom.Comparisons
import all Broom.Costs
import all Broom.Defs
import all Broom.DegreeSix
import all Broom.Derivative
import all Broom.GraphForest
import all Broom.Handles
import all Broom.Normalization
import all Broom.Optimization
import all Broom.Parent
import all Broom.PathCosts
import all Broom.Paths
import all Broom.Peak
import all Broom.Perron
import all Broom.Rigidity
import all Broom.RootBounds
import all Broom.Slope
import all Broom.DeepLayer
import all Broom.FirstLayer
import all Broom.Fork
import all Broom.ForkAttainment
import all Broom.ForkEstimates
import all Broom.ForkGap
import all Broom.ForkOrder
import all Broom.ForkTopology
import all Broom.Prefix
import all Broom.RadiusStability
import all Broom.RunnerUp
import all Broom.Stability
import all Broom.WeightStability
import all Broom.Solution
import all Broom.Spectral
import all Broom.Tangents
import all Broom.Tree
import all Broom.Uniform

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Lemma 5", ``Broom.tree),
   ("Lemma 3", ``Broom.merge),
   ("Lemma 6", ``Broom.costs),
   ("Lemma 8", ``Broom.slope),
   ("Lemma 10", ``Broom.limitCost),
   ("Path formulas", ``Broom.pathClosed),
   ("Boundary values", ``Broom.pathBoundary),
   ("Path increments", ``Broom.pathIncrements),
   ("Strict subadditivity", ``Broom.strictMerge),
   ("Path profile", ``Broom.pathProfile),
   ("Determinant identity", ``Broom.pathDeterminant),
   ("Deep mass difference", ``Broom.deepIncrement),
   ("Subadditivity at the cutoff", ``Broom.tailSubadditive),
   ("Canonical forest comparison", ``Broom.pathTree),
   ("Root bounds", ``Broom.rootCosts),
   ("Strong root bound", ``Broom.strongRootCosts),
   ("Spectral monotonicity", ``Broom.pathAntitone),
   ("Pointwise path limits", ``Broom.pathLimit),
   ("Degree six root", ``Broom.degreeSixRoot),
   ("Derivative estimate", ``Broom.pathDerivative),
   ("Feasible monotonicity", ``Broom.feasibleIncreasing),
   ("Degree six forest bound", ``Broom.degreeSixBound),
   ("Endpoint comparison", ``Broom.degreeSixUpper),
   ("Limit of the centrality", ``Broom.degreeSixLimit),
   ("Order nine", ``Broom.upperAtNine),
   ("Small spectral radius", ``Broom.smallRadius),
   ("Large degrees", ``Broom.degreeSevenEight),
   ("Uniform comparison", ``Broom.uniformComparison),
   ("Low degrees", ``Broom.lowDegree),
   ("Scalar star bound", ``Broom.starOptimum),
   ("Scalar broom bound", ``Broom.broomOptimum),
   ("Graph forest", ``Broom.peakForest),
   ("Bounds at a peak", ``Broom.peakRadius),
   ("Graph reduction", ``Broom.graphRootData),
   ("Orders one and two", ``Broom.tinyOrders),
   ("Star characterization", ``Broom.graphStar),
   ("Broom characterization", ``Broom.graphBroom),
   ("Star attainment", ``Broom.starAttainment),
   ("Broom attainment", ``Broom.broomAttainment),
   ("Positive eigenvector existence", ``Broom.perronExists),
   ("Spectral dominance", ``Broom.perronDominates),
   ("Uniqueness up to scale", ``Broom.perronUnique),
   ("Normalizations", ``Broom.normalizePeak),
   ("Star share", ``Broom.starShare),
   ("Broom share", ``Broom.broomShare),
   ("Star centralization", ``Broom.starDeficit),
   ("Broom centralization", ``Broom.broomDeficit),
   ("Lemma 14", ``Broom.radiusStability),
   ("Lemma 15", ``Broom.firstForkGap),
   ("Theorem 16, Theorem A", ``Broom.forkStability),
   ("Theorem 16, Theorem A", ``Broom.peakStability),
   ("Theorem 17, Theorem A", ``Broom.eventualBroom),
   ("Lemma 20", ``Broom.otherForkBound),
   ("Lemma 19", ``Broom.forkCost),
   ("Lemma 18", ``Broom.forkAttainment),
   ("Lemma 19", ``Broom.forkLimit),
   ("Theorem 21, Theorem B", ``Broom.forkInterval),
   ("Theorem 21, Theorem B", ``Broom.secondExtremum),
   ("Theorem 21, Theorem B", ``Broom.runnerUp)]

meta def solutionResults : List Name :=
  [``BroomChallenge.tree,
   ``BroomChallenge.merge,
   ``BroomChallenge.costs,
   ``BroomChallenge.slope,
   ``BroomChallenge.limitCost,
   ``BroomChallenge.pathClosed,
   ``BroomChallenge.pathBoundary,
   ``BroomChallenge.pathIncrements,
   ``BroomChallenge.strictMerge,
   ``BroomChallenge.pathProfile,
   ``BroomChallenge.pathDeterminant,
   ``BroomChallenge.deepIncrement,
   ``BroomChallenge.tailSubadditive,
   ``BroomChallenge.pathTree,
   ``BroomChallenge.rootCosts,
   ``BroomChallenge.strongRootCosts,
   ``BroomChallenge.pathAntitone,
   ``BroomChallenge.pathLimit,
   ``BroomChallenge.degreeSixRoot,
   ``BroomChallenge.pathDerivative,
   ``BroomChallenge.feasibleIncreasing,
   ``BroomChallenge.degreeSixBound,
   ``BroomChallenge.degreeSixUpper,
   ``BroomChallenge.degreeSixLimit,
   ``BroomChallenge.upperAtNine,
   ``BroomChallenge.smallRadius,
   ``BroomChallenge.degreeSevenEight,
   ``BroomChallenge.uniformComparison,
   ``BroomChallenge.lowDegree,
   ``BroomChallenge.starOptimum,
   ``BroomChallenge.broomOptimum,
   ``BroomChallenge.peakForest,
   ``BroomChallenge.peakRadius,
   ``BroomChallenge.graphRootData,
   ``BroomChallenge.tinyOrders,
   ``BroomChallenge.graphStar,
   ``BroomChallenge.graphBroom,
   ``BroomChallenge.starAttainment,
   ``BroomChallenge.broomAttainment,
   ``BroomChallenge.perronExists,
   ``BroomChallenge.perronDominates,
   ``BroomChallenge.perronUnique,
   ``BroomChallenge.normalizePeak,
   ``BroomChallenge.starShare,
   ``BroomChallenge.broomShare,
   ``BroomChallenge.starDeficit,
   ``BroomChallenge.broomDeficit,
   ``BroomChallenge.radiusStability,
   ``BroomChallenge.firstForkGap,
   ``BroomChallenge.forkStability,
   ``BroomChallenge.peakStability,
   ``BroomChallenge.eventualBroom,
   ``BroomChallenge.otherForkBound,
   ``BroomChallenge.forkCost,
   ``BroomChallenge.forkAttainment,
   ``BroomChallenge.forkLimit,
   ``BroomChallenge.forkInterval,
   ``BroomChallenge.secondExtremum,
   ``BroomChallenge.runnerUp]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`Broom).isPrefixOf m && m != `Broom.Challenge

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
