module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all Entrance.Avoidance
import all Entrance.BrownianShift
import all Entrance.Budget
import all Entrance.Characteristic
import all Entrance.Clock
import all Entrance.ClockFactor
import all Entrance.ClockMoments
import all Entrance.Comparisons
import all Entrance.Components
import all Entrance.Conditioning
import all Entrance.Converse
import all Entrance.Copies
import all Entrance.Criteria
import all Entrance.Curve
import all Entrance.Defs
import all Entrance.Drift
import all Entrance.DriftedNormal
import all Entrance.Driver
import all Entrance.DyadicPaths
import all Entrance.DyadicTail
import all Entrance.Escape
import all Entrance.ExpLaw
import all Entrance.FactorLimit
import all Entrance.Filtration
import all Entrance.First
import all Entrance.FixedScale
import all Entrance.ForwardBase
import all Entrance.ForwardBins
import all Entrance.ForwardBound
import all Entrance.ForwardCollision
import all Entrance.ForwardCompact
import all Entrance.ForwardCover
import all Entrance.ForwardExcursions
import all Entrance.ForwardIntervals
import all Entrance.ForwardLimit
import all Entrance.ForwardMoment
import all Entrance.ForwardPairs
import all Entrance.ForwardPassage
import all Entrance.ForwardRank
import all Entrance.ForwardScheme
import all Entrance.ForwardSort
import all Entrance.ForwardTail
import all Entrance.ForwardTransfer
import all Entrance.ForwardWeak
import all Entrance.Gaussian
import all Entrance.Graph
import all Entrance.GraphLaw
import all Entrance.GridLaw
import all Entrance.GridReflection
import all Entrance.Increments
import all Entrance.InverseFDD
import all Entrance.InverseGrid
import all Entrance.InverseGrowth
import all Entrance.InverseInterior
import all Entrance.InverseLevel
import all Entrance.InverseMonitor
import all Entrance.InverseQuantize
import all Entrance.InverseReadings
import all Entrance.InverseTests
import all Entrance.JointPassage
import all Entrance.JumpMass
import all Entrance.JumpRate
import all Entrance.Kernel
import all Entrance.LineMaximum
import all Entrance.Marked
import all Entrance.Marking
import all Entrance.Maximal
import all Entrance.Mesh
import all Entrance.NestedBoundary
import all Entrance.NestedComponents
import all Entrance.NestedFibers
import all Entrance.NestedGroups
import all Entrance.NestedInduction
import all Entrance.NestedJoint
import all Entrance.NestedTrace
import all Entrance.Observations
import all Entrance.Observed
import all Entrance.OneLevel
import all Entrance.Oscillation
import all Entrance.Overshoot
import all Entrance.Passage
import all Entrance.Port
import all Entrance.Prefixes
import all Entrance.ProfileTest
import all Entrance.Profiles
import all Entrance.Queue
import all Entrance.Ranked
import all Entrance.ReflectedLaw
import all Entrance.Residual
import all Entrance.Return
import all Entrance.Rigidity
import all Entrance.Rows
import all Entrance.Scale
import all Entrance.Scaling
import all Entrance.Series
import all Entrance.Signs
import all Entrance.SmallSteps
import all Entrance.Solution
import all Entrance.Support
import all Entrance.Suprema
import all Entrance.Swap
import all Entrance.Symmetrize
import all Entrance.Tails
import all Entrance.TerminalStrip
import all Entrance.Transfer
import all Entrance.Trials
import all Entrance.UniformRows
import all Entrance.Universal
import all Entrance.Variance
import all Entrance.WienerExistence
import all Entrance.WienerFacts

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("lem:queue", ``Entrance.queueIdentity),
   ("lem:curvature", ``Entrance.curvature),
   ("lem:test", ``Entrance.driftTest),
   ("lem:scale", ``Entrance.scaleBound),
   ("lem:budget", ``Entrance.squareBudget),
   ("thm:identify", ``Entrance.identify),
   ("lem:return", ``Entrance.inputLimits),
   ("lem:clock-test", ``Entrance.queueBounds),
   ("lem:draw-product", ``Entrance.trialIdentity),
   ("lem:truncation", ``Entrance.truncationBound),
   ("lem:split", ``Entrance.splitMoment),
   ("thm:escape", ``Entrance.escapeTime),
   ("lem:level-scale", ``Entrance.levelScale),
   ("lem:jump-transform", ``Entrance.jumpTransform),
   ("lem:subquadratic", ``Entrance.subquadratic),
   ("thm:variance-rate", ``Entrance.varianceRate),
   ("lem:clipped-jensen", ``Entrance.clippedJensen),
   ("lem:short-budget", ``Entrance.shortBudget),
   ("lem:fixed-drift", ``Entrance.driftAtLevel),
   ("thm:fixed-identify", ``Entrance.identifyAtLevel),
   ("lem:normal-shape", ``Entrance.normalTailShape),
   ("lem:normal-tail", ``Entrance.millsLimit),
   ("lem:normal-shift", ``Entrance.normalShift),
   ("lem:reflection", ``Entrance.reflectionLimit),
   ("lem:gaussian-lower", ``Entrance.gaussianLower),
   ("lem:terminal-test", ``Entrance.terminalTest),
   ("lem:survival-test", ``Entrance.survivalTestBound),
   ("thm:observed-escape", ``Entrance.escapeFromObservation),
   ("lem:queue-crossing", ``Entrance.queueCrossing),
   ("lem:shift-cdf", ``Entrance.shiftedCDF),
   ("thm:compact-bounds", ``Entrance.compactBounds),
   ("lem:extract-weights", ``Entrance.extractWeights),
   ("lem:prefix-upper", ``Entrance.prefixUpper),
   ("thm:profile-identification", ``Entrance.identifyProfile),
   ("thm:array-converse", ``Entrance.arrayConverse),
   ("lem:marked-subset", ``Entrance.markedSubsetLaw),
   ("lem:graph-queue", ``Entrance.graphQueue),
   ("lem:mark-continuity", ``Entrance.markContinuity),
   ("lem:mark-components", ``Entrance.markComponents),
   ("lem:mass-transfer", ``Entrance.massTransfer),
   ("thm:graph-converse", ``Entrance.graphConverse),
   ("thm:mass-converse", ``Entrance.massConverse),
   ("lem:sign-maximum", ``Entrance.signMaximum),
   ("lem:clock-estimate", ``Entrance.clockEstimate),
   ("thm:graph-necessity", ``Entrance.graphNecessity),
   ("thm:mass-necessity", ``Entrance.massNecessity),
   ("lem:weak-crossing", ``Entrance.weakCrossing),
   ("lem:supremum-cdf", ``Entrance.supremumCDF),
   ("lem:reference-observation", ``Entrance.referenceObservation),
   ("lem:process-comparisons", ``Entrance.processComparisons),
   ("lem:profile-passage", ``Entrance.profilePassage),
   ("thm:single-mark", ``Entrance.singleMarkConverse),
   ("thm:component-converse", ``Entrance.componentConverse),
   ("lem:prefix-maximum", ``Entrance.prefixMaximum),
   ("lem:driver-paths", ``Entrance.driverPaths),
   ("thm:driver-mark", ``Entrance.driverMarkConverse),
   ("thm:driver-component", ``Entrance.driverComponentConverse),
   ("thm:profile-supremum", ``Entrance.profileSupremum),
   ("thm:universal-profiles", ``Entrance.universalProfiles),
   ("lem:scaled", ``Entrance.scaledProfile),
   ("lem:uniform", ``Entrance.uniformExample),
   ("lem:wiener", ``Entrance.wienerLaw),
   ("thm:marked", ``Entrance.markedCriterion),
   ("thm:common", ``Entrance.commonLimit),
   ("lem:sorting", ``Entrance.Forward.sortCost),
   ("lem:joint", ``Entrance.Forward.jointMark),
   ("lem:jointpassage", ``Entrance.Forward.jointPassage),
   ("lem:regular", ``Entrance.Forward.regularBase),
   ("lem:samplelimit", ``Entrance.Forward.sampleLimit),
   ("lem:risk", ``Entrance.Forward.Estimates.sampleRisk),
   ("lem:excursions", ``Entrance.Forward.sampleExcursions),
   ("thm:forward", ``Entrance.Forward.recover),
   ("lem:exists", ``Entrance.Wiener.existsWiener),
   ("thm:component", ``Entrance.entranceCriterion),
   ("thm:ranked", ``Entrance.rankedCriterion),
   ("thm:shared", ``Entrance.sharedCriterion)]

meta def solutionResults : List Name :=
  [``EntranceChallenge.queueIdentity,
   ``EntranceChallenge.curvature,
   ``EntranceChallenge.driftTest,
   ``EntranceChallenge.scaleBound,
   ``EntranceChallenge.squareBudget,
   ``EntranceChallenge.identify,
   ``EntranceChallenge.inputLimits,
   ``EntranceChallenge.queueBounds,
   ``EntranceChallenge.trialIdentity,
   ``EntranceChallenge.truncationBound,
   ``EntranceChallenge.splitMoment,
   ``EntranceChallenge.escapeTime,
   ``EntranceChallenge.levelScale,
   ``EntranceChallenge.jumpTransform,
   ``EntranceChallenge.subquadratic,
   ``EntranceChallenge.varianceRate,
   ``EntranceChallenge.clippedJensen,
   ``EntranceChallenge.shortBudget,
   ``EntranceChallenge.driftAtLevel,
   ``EntranceChallenge.identifyAtLevel,
   ``EntranceChallenge.normalTailShape,
   ``EntranceChallenge.millsLimit,
   ``EntranceChallenge.normalShift,
   ``EntranceChallenge.reflectionLimit,
   ``EntranceChallenge.gaussianLower,
   ``EntranceChallenge.terminalTest,
   ``EntranceChallenge.survivalTestBound,
   ``EntranceChallenge.escapeFromObservation,
   ``EntranceChallenge.queueCrossing,
   ``EntranceChallenge.shiftedCDF,
   ``EntranceChallenge.compactBounds,
   ``EntranceChallenge.extractWeights,
   ``EntranceChallenge.prefixUpper,
   ``EntranceChallenge.identifyProfile,
   ``EntranceChallenge.arrayConverse,
   ``EntranceChallenge.markedSubsetLaw,
   ``EntranceChallenge.graphQueue,
   ``EntranceChallenge.markContinuity,
   ``EntranceChallenge.markComponents,
   ``EntranceChallenge.massTransfer,
   ``EntranceChallenge.graphConverse,
   ``EntranceChallenge.massConverse,
   ``EntranceChallenge.signMaximum,
   ``EntranceChallenge.clockEstimate,
   ``EntranceChallenge.graphNecessity,
   ``EntranceChallenge.massNecessity,
   ``EntranceChallenge.weakCrossing,
   ``EntranceChallenge.supremumCDF,
   ``EntranceChallenge.referenceObservation,
   ``EntranceChallenge.processComparisons,
   ``EntranceChallenge.profilePassage,
   ``EntranceChallenge.singleMarkConverse,
   ``EntranceChallenge.componentConverse,
   ``EntranceChallenge.prefixMaximum,
   ``EntranceChallenge.driverPaths,
   ``EntranceChallenge.driverMarkConverse,
   ``EntranceChallenge.driverComponentConverse,
   ``EntranceChallenge.profileSupremum,
   ``EntranceChallenge.universalProfiles,
   ``EntranceChallenge.scaledProfile,
   ``EntranceChallenge.uniformExample,
   ``EntranceChallenge.wienerLaw,
   ``EntranceChallenge.markedCriterion,
   ``EntranceChallenge.commonLimit,
   ``EntranceChallenge.existsWiener,
   ``EntranceChallenge.entranceCriterion,
   ``EntranceChallenge.rankedCriterion,
   ``EntranceChallenge.sharedCriterion]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`Entrance).isPrefixOf m && m != `Entrance.Challenge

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
