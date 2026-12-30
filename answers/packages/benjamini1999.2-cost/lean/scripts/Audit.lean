module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all FiberBound.Action
import all FiberBound.Activity
import all FiberBound.Adjacency
import all FiberBound.Approximation
import all FiberBound.AxisBalance
import all FiberBound.AxisCoordinates
import all FiberBound.AxisCriterion
import all FiberBound.AxisDebit
import all FiberBound.AxisDefs
import all FiberBound.AxisDensity
import all FiberBound.AxisDirections
import all FiberBound.AxisEdges
import all FiberBound.AxisEstimate
import all FiberBound.AxisExact
import all FiberBound.AxisExample
import all FiberBound.AxisFinite
import all FiberBound.AxisGates
import all FiberBound.AxisLayer
import all FiberBound.AxisLines
import all FiberBound.AxisLower
import all FiberBound.AxisModel
import all FiberBound.AxisPacking
import all FiberBound.AxisPeriod
import all FiberBound.AxisPrice
import all FiberBound.AxisRail
import all FiberBound.AxisRows
import all FiberBound.AxisSelection
import all FiberBound.AxisSpare
import all FiberBound.AxisSpoke
import all FiberBound.AxisTariff
import all FiberBound.AxisTokens
import all FiberBound.AxisTrack
import all FiberBound.AxisUpper
import all FiberBound.AxisWitness
import all FiberBound.AxisYield
import all FiberBound.Bags
import all FiberBound.Balls
import all FiberBound.BondDefs
import all FiberBound.Bounds
import all FiberBound.Cartesian
import all FiberBound.CartesianFinite
import all FiberBound.CartesianGraph
import all FiberBound.CartesianLaws
import all FiberBound.CartesianTriple
import all FiberBound.CartesianWindow
import all FiberBound.Cayley
import all FiberBound.Charges
import all FiberBound.Clique
import all FiberBound.Components
import all FiberBound.Coordinates
import all FiberBound.Copies
import all FiberBound.Cover
import all FiberBound.CubicBall
import all FiberBound.CubicBudget
import all FiberBound.CubicCount
import all FiberBound.CubicDefs
import all FiberBound.CubicLines
import all FiberBound.CubicModel
import all FiberBound.CubicPrice
import all FiberBound.CubicSmall
import all FiberBound.CubicTransport
import all FiberBound.CubicWitness
import all FiberBound.Defs
import all FiberBound.Dispersion
import all FiberBound.Edges
import all FiberBound.Envelope
import all FiberBound.Excess
import all FiberBound.Extremes
import all FiberBound.Family
import all FiberBound.FlagDefs
import all FiberBound.Four
import all FiberBound.Frames
import all FiberBound.General
import all FiberBound.Growth
import all FiberBound.GrowthBonus
import all FiberBound.GrowthCurve
import all FiberBound.GrowthFill
import all FiberBound.GrowthPatch
import all FiberBound.GrowthSample
import all FiberBound.GrowthState
import all FiberBound.GrowthStep
import all FiberBound.GrowthWinners
import all FiberBound.Ideal
import all FiberBound.Interval
import all FiberBound.IntervalArrow
import all FiberBound.IntervalBalance
import all FiberBound.IntervalCompact
import all FiberBound.IntervalEndpoint
import all FiberBound.IntervalLower
import all FiberBound.IntervalMix
import all FiberBound.InvBound
import all FiberBound.Joint
import all FiberBound.LayerGraph
import all FiberBound.Main
import all FiberBound.Merging
import all FiberBound.Moments
import all FiberBound.Outside
import all FiberBound.Packing
import all FiberBound.Periods
import all FiberBound.Piece
import all FiberBound.Ports
import all FiberBound.Prices
import all FiberBound.Priorities
import all FiberBound.ProductLaws
import all FiberBound.Quiet
import all FiberBound.Realize
import all FiberBound.Region
import all FiberBound.Renewal
import all FiberBound.RenewalClusters
import all FiberBound.RenewalGain
import all FiberBound.RenewalJoin
import all FiberBound.RenewalMix
import all FiberBound.RenewalSeparation
import all FiberBound.RenewalUpper
import all FiberBound.Sampling
import all FiberBound.Segments
import all FiberBound.Selection
import all FiberBound.Solution
import all FiberBound.Stars
import all FiberBound.Strict
import all FiberBound.Sum
import all FiberBound.Symmetry
import all FiberBound.Threshold
import all FiberBound.Transfer
import all FiberBound.TransferGain
import all FiberBound.Transport
import all FiberBound.Tree
import all FiberBound.TreeDefs
import all FiberBound.Twists
import all FiberBound.Universal
import all FiberBound.VAlarms
import all FiberBound.VAnchor
import all FiberBound.VAverage
import all FiberBound.VCopies
import all FiberBound.VDefs
import all FiberBound.VDensity
import all FiberBound.VEstimate
import all FiberBound.VFinite
import all FiberBound.VForms
import all FiberBound.VFrequencies
import all FiberBound.VGraft
import all FiberBound.VInvariant
import all FiberBound.VKey
import all FiberBound.VMarginal
import all FiberBound.VMarginalDefs
import all FiberBound.VObservations
import all FiberBound.VPhase
import all FiberBound.VPoly
import all FiberBound.VPrograms
import all FiberBound.VReturns
import all FiberBound.VSampling
import all FiberBound.VTags
import all FiberBound.VTrace
import all FiberBound.VTree
import all FiberBound.VUpper
import all FiberBound.VViews
import all FiberBound.VWindow
import all FiberBound.Winners

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) :=
  [("Newman (1977)", ``FiberBound.Axis.tilePeriod)]

meta def paperResults : List (String × Name) :=
  [("Equation (1)", ``FiberBound.isoperimetry),
   ("Equation (7)", ``FiberBound.degreeFour),
   ("Theorem F", ``FiberBound.bondRegion),
   ("Theorem F, partition formulation", ``FiberBound.closedRegion),
   ("Theorem B", ``FiberBound.universal),
   ("Theorem C", ``FiberBound.strictBound),
   ("Theorem C, bond formulation", ``FiberBound.bondThreshold),
   ("Corollary 21", ``FiberBound.sharpFactor),
   ("Corollary 22", ``FiberBound.sharpDiscrepancy),
   ("Lemma 3", ``FiberBound.completion),
   ("Equation (11)", ``FiberBound.transport),
   ("Proposition 10", ``FiberBound.translateBound),
   ("Proposition 11", ``FiberBound.isolatedBound),
   ("Proposition 4", ``FiberBound.nonattainment),
   ("Theorem 12", ``FiberBound.strictGap),
   ("Lemma 13", ``FiberBound.cayleyModel),
   ("Lemma 14", ``FiberBound.piece),
   ("Equation (14)", ``FiberBound.projected),
   ("Proposition 15", ``FiberBound.finiteThreshold),
   ("Equation (15)", ``FiberBound.singleBudget),
   ("Equation (16)", ``FiberBound.singleBall),
   ("Equation (17)", ``FiberBound.partition),
   ("Proposition 16", ``FiberBound.invariantUpper),
   ("Equation (18)", ``FiberBound.periodicInvariant),
   ("Proposition 17", ``FiberBound.periodicConstruction),
   ("Equation (19)", ``FiberBound.cuts),
   ("Equation (20)", ``FiberBound.separation),
   ("Lemma 18", ``FiberBound.selector),
   ("Theorem 19", ``FiberBound.flagFamily),
   ("Equation (23)", ``FiberBound.additiveExamples),
   ("Theorem 20", ``FiberBound.sharpEnvelope),
   ("Equation (28)", ``FiberBound.envelopeEstimate),
   ("Theorem H", ``FiberBound.Virtual.virtuallyFree),
   ("Theorem I", ``FiberBound.Virtual.Marginal.marginalExact),
   ("Corollary 1", ``FiberBound.Virtual.Marginal.signedOptimum),
   ("Main theorem", ``FiberBound.Cubic.degreeThree),
   ("Lemma 23", ``FiberBound.Virtual.windowExists),
   ("Lemma 24", ``FiberBound.Virtual.Marginal.queryWindow),
   ("Lemma 25", ``FiberBound.Virtual.coneCriterion),
   ("Proposition 26", ``FiberBound.Virtual.finiteExact),
   ("Lemma 27", ``FiberBound.Virtual.tagFrequencies),
   ("Lemma 28", ``FiberBound.Virtual.phaseCut),
   ("Proposition 29", ``FiberBound.Virtual.invariantExact),
   ("Lemma 5", ``FiberBound.Cubic.decagonModel),
   ("Lemma 6", ``FiberBound.Cubic.portPrice),
   ("Proposition 7", ``FiberBound.Cubic.decagonFinite),
   ("Proposition 8", ``FiberBound.Cubic.decagonInvariant),
   ("Proposition 9", ``FiberBound.Cubic.lowDegree),
   ("Theorem J", ``FiberBound.Axis.tilingCriterion),
   ("Corollary 2", ``FiberBound.Axis.packingBounds),
   ("Lemma 30", ``FiberBound.Axis.axisGraph),
   ("Lemma 31", ``FiberBound.Axis.gateEstimate),
   ("Proposition 32", ``FiberBound.Axis.axisFinite),
   ("Proposition 33", ``FiberBound.Axis.packingUpper),
   ("Proposition 34", ``FiberBound.Axis.packingLower),
   ("Lemma 35", ``FiberBound.Axis.tilePeriod),
   ("Corollary 36", ``FiberBound.Axis.rankTwo),
   ("Theorem K", ``FiberBound.Axis.rankTwoExact),
   ("Proposition 37", ``FiberBound.Axis.chargeUpper),
   ("Proposition 38", ``FiberBound.Axis.trackLower),
   ("Equation (3)", ``FiberBound.infiniteProfile),
   ("Equation (2)", ``FiberBound.zeroProfile),
   ("Equation (4)", ``FiberBound.partialPriority),
   ("Theorem D", ``FiberBound.optimizedBound),
   ("Equation (5)", ``FiberBound.productThresholds),
   ("Theorem E", ``FiberBound.addThresholds),
   ("Theorem G", ``FiberBound.uniformRegion),
   ("Equation (8)", ``FiberBound.exactDegreeRegion),
   ("Equation (6)", ``FiberBound.everyDegreeGap),
   ("Theorem A", ``FiberBound.rootInterval),
   ("Equation (13)", ``FiberBound.bonusBound)]

meta def solutionResults : List Name :=
  [``FiberBoundChallenge.isoperimetry,
   ``FiberBoundChallenge.degreeFour,
   ``FiberBoundChallenge.bondRegion,
   ``FiberBoundChallenge.closedRegion,
   ``FiberBoundChallenge.universal,
   ``FiberBoundChallenge.strictBound,
   ``FiberBoundChallenge.bondThreshold,
   ``FiberBoundChallenge.sharpFactor,
   ``FiberBoundChallenge.sharpDiscrepancy,
   ``FiberBoundChallenge.completion,
   ``FiberBoundChallenge.transport,
   ``FiberBoundChallenge.translateBound,
   ``FiberBoundChallenge.isolatedBound,
   ``FiberBoundChallenge.nonattainment,
   ``FiberBoundChallenge.strictGap,
   ``FiberBoundChallenge.cayleyModel,
   ``FiberBoundChallenge.piece,
   ``FiberBoundChallenge.projected,
   ``FiberBoundChallenge.finiteThreshold,
   ``FiberBoundChallenge.singleBudget,
   ``FiberBoundChallenge.singleBall,
   ``FiberBoundChallenge.partition,
   ``FiberBoundChallenge.invariantUpper,
   ``FiberBoundChallenge.periodicInvariant,
   ``FiberBoundChallenge.periodicConstruction,
   ``FiberBoundChallenge.cuts,
   ``FiberBoundChallenge.separation,
   ``FiberBoundChallenge.selector,
   ``FiberBoundChallenge.flagFamily,
   ``FiberBoundChallenge.additiveExamples,
   ``FiberBoundChallenge.sharpEnvelope,
   ``FiberBoundChallenge.envelopeEstimate,
   ``FiberBoundChallenge.virtuallyFree,
   ``FiberBoundChallenge.marginalExact,
   ``FiberBoundChallenge.signedOptimum,
   ``FiberBoundChallenge.degreeThree,
   ``FiberBoundChallenge.windowExists,
   ``FiberBoundChallenge.queryWindow,
   ``FiberBoundChallenge.coneCriterion,
   ``FiberBoundChallenge.finiteExact,
   ``FiberBoundChallenge.tagFrequencies,
   ``FiberBoundChallenge.phaseCut,
   ``FiberBoundChallenge.invariantExact,
   ``FiberBoundChallenge.decagonModel,
   ``FiberBoundChallenge.portPrice,
   ``FiberBoundChallenge.decagonFinite,
   ``FiberBoundChallenge.decagonInvariant,
   ``FiberBoundChallenge.lowDegree,
   ``FiberBoundChallenge.tilingCriterion,
   ``FiberBoundChallenge.packingBounds,
   ``FiberBoundChallenge.axisGraph,
   ``FiberBoundChallenge.gateEstimate,
   ``FiberBoundChallenge.axisFinite,
   ``FiberBoundChallenge.packingUpper,
   ``FiberBoundChallenge.packingLower,
   ``FiberBoundChallenge.tilePeriod,
   ``FiberBoundChallenge.rankTwo,
   ``FiberBoundChallenge.rankTwoExact,
   ``FiberBoundChallenge.chargeUpper,
   ``FiberBoundChallenge.trackLower,
   ``FiberBoundChallenge.infiniteProfile,
   ``FiberBoundChallenge.zeroProfile,
   ``FiberBoundChallenge.partialPriority,
   ``FiberBoundChallenge.optimizedBound,
   ``FiberBoundChallenge.productThresholds,
   ``FiberBoundChallenge.addThresholds,
   ``FiberBoundChallenge.uniformRegion,
   ``FiberBoundChallenge.exactDegreeRegion,
   ``FiberBoundChallenge.everyDegreeGap,
   ``FiberBoundChallenge.rootInterval,
   ``FiberBoundChallenge.bonusBound]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`FiberBound).isPrefixOf m && m != `FiberBound.Challenge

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
