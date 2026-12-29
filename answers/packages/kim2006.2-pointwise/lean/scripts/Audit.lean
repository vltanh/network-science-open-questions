module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all RankTilt.Auxiliaries
import all RankTilt.BernLinear
import all RankTilt.Bernoulli
import all RankTilt.Blockers
import all RankTilt.Bracket
import all RankTilt.BulkError
import all RankTilt.BulkLimit
import all RankTilt.Cheap
import all RankTilt.Comparison
import all RankTilt.ComparisonLocal
import all RankTilt.Components
import all RankTilt.Correlation
import all RankTilt.Critical
import all RankTilt.Crossing
import all RankTilt.Decoupling
import all RankTilt.Defs
import all RankTilt.DegreeSample
import all RankTilt.Displacement
import all RankTilt.Exposure
import all RankTilt.Exterior
import all RankTilt.ExtremeRate
import all RankTilt.FarMoments
import all RankTilt.FixedSize
import all RankTilt.Gain
import all RankTilt.GainControl
import all RankTilt.GainSum
import all RankTilt.Gram
import all RankTilt.Interactions
import all RankTilt.Kernel
import all RankTilt.Level
import all RankTilt.Likelihood
import all RankTilt.Linearization
import all RankTilt.Live
import all RankTilt.LiveMoments
import all RankTilt.Loads
import all RankTilt.LocalDrift
import all RankTilt.Marginal
import all RankTilt.MomentTime
import all RankTilt.Moments
import all RankTilt.Motion
import all RankTilt.MoveScale
import all RankTilt.Normalizer
import all RankTilt.Obstruction
import all RankTilt.Occupancy
import all RankTilt.OuterForm
import all RankTilt.PairKernel
import all RankTilt.Quadratic
import all RankTilt.RankCost
import all RankTilt.RateErrors
import all RankTilt.RawMoment
import all RankTilt.Relocation
import all RankTilt.Replacement
import all RankTilt.RootMoments
import all RankTilt.ScaleData
import all RankTilt.ScaleLimit
import all RankTilt.ScaleMatrix
import all RankTilt.ScaleTail
import all RankTilt.Secant
import all RankTilt.Sensitivity
import all RankTilt.Series
import all RankTilt.ShortRange
import all RankTilt.SignedDrift
import all RankTilt.SiteForms
import all RankTilt.SmoothLaw
import all RankTilt.SmoothScales
import all RankTilt.Solution
import all RankTilt.Stationary
import all RankTilt.Swaps
import all RankTilt.Tangent
import all RankTilt.TerminalScale
import all RankTilt.Tilt
import all RankTilt.TwoExchanges
import all RankTilt.UniformRanks
import all RankTilt.VisitScale
import all RankTilt.Weighted
import all RankTilt.Weights

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("§2.5, expansion in subsets", ``RankTilt.product),
   ("Lemma 2", ``RankTilt.difference),
   ("§2.5, exponential increments", ``RankTilt.increment),
   ("Auxiliary estimate", ``RankTilt.corners),
   ("§2.7, cubic products", ``RankTilt.centered),
   ("Auxiliary estimate", ``RankTilt.cover),
   ("§3.3, pointwise normalization", ``RankTilt.normalize),
   ("§2.5, product estimate", ``RankTilt.rankMoment),
   ("§2.5, rank criterion", ``RankTilt.assignmentBound),
   ("§2.5, two auxiliary sites", ``RankTilt.centeredTests),
   ("Auxiliary estimate", ``RankTilt.exponentialError),
   ("Auxiliary estimate", ``RankTilt.mixedEstimate),
   ("Auxiliary estimate", ``RankTilt.integrateDrift),
   ("§3.2, stationary equation", ``RankTilt.seriesDerivative),
   ("§2.9, generating function", ``RankTilt.seriesBounds),
   ("§3.2, optimizing the rate", ``RankTilt.degreeMeanBounds),
   ("Proposition 8, positive root", ``RankTilt.criticalPoint),
   ("Proposition 8, rate", ``RankTilt.variational),
   ("§3.3, sign below the threshold", ``RankTilt.subcritical),
   ("§3.5, sign above the threshold", ``RankTilt.supercritical),
   ("§2.4, independent ranks", ``RankTilt.independentRanks),
   ("Lemma 3", ``RankTilt.kernelSum),
   ("§2.4, summing the drift", ``RankTilt.kernelRemainder),
   ("§2.5, smooth gain", ``RankTilt.gainBounds),
   ("§2.7, Taylor bound", ``RankTilt.gainRemainder),
   ("§2.5, mixed variation", ``RankTilt.gainMixed),
   ("Auxiliary estimate", ``RankTilt.normalizer),
   ("§2.5, prescribed ranks", ``RankTilt.pinBound),
   ("§2.5, exterior sites", ``RankTilt.liveBound),
   ("§2.5, star bound", ``RankTilt.starBound),
   ("§2.5, cost of moving a prescribed set", ``RankTilt.displacementEstimate),
   ("§2.5, prescribed ranks under the smooth tilt", ``RankTilt.prescribedRanks),
   ("§2.5, tail estimate", ``RankTilt.highDeficit),
   ("§2.4, rank costs", ``RankTilt.rankCosts),
   ("§2.4, variation", ``RankTilt.pairOscillation),
   ("§2.4, signed test", ``RankTilt.pairExchange),
   ("§2.4, exterior labels", ``RankTilt.exteriorCost),
   ("§2.4, local comparison", ``RankTilt.localComparison),
   ("§2.4, exterior correlations", ``RankTilt.pairCorrelation),
   ("§2.4, centred variation", ``RankTilt.pairSensitivity),
   ("§2.4, second moment", ``RankTilt.pairSensitivityMoment),
   ("§2.4, uniform rank test", ``RankTilt.uniformKernel),
   ("§2.4, first-order drift", ``RankTilt.pairDrift),
   ("§2.4, third moment", ``RankTilt.tripleDrift),
   ("§2.4, centred blockers", ``RankTilt.obstructionExpansion),
   ("§2.4, total error", ``RankTilt.pairErrorSum),
   ("Proposition 4, interaction model", ``RankTilt.pairLaw),
   ("§2.4, deterministic correction", ``RankTilt.pairCorrectionBound),
   ("§2.4, bounded scale", ``RankTilt.bulkAtScale),
   ("§2.4, convergence", ``RankTilt.bulkLimit),
   ("§2.6, linear exponent", ``RankTilt.bernLinear),
   ("Lemma 6", ``RankTilt.quadraticBound),
   ("§2.6, absent middle site", ``RankTilt.outerBound),
   ("§2.6, fixed size", ``RankTilt.subsetConditioning),
   ("§2.4, centred exponent", ``RankTilt.rawPairMoment),
   ("§2.7, weighted exponential transfer", ``RankTilt.weightedTransfer),
   ("§2.7, typical orders", ``RankTilt.controlledMass),
   ("§2.7, fixed time", ``RankTilt.oneMoment),
   ("§2.7, log moment", ``RankTilt.smoothUpper),
   ("§2.7, pair lower bound", ``RankTilt.truncatedPairLaw),
   ("§2.7, Jensen lower bound", ``RankTilt.trimmedLower),
   ("§2.8, visit probability", ``RankTilt.levelTail),
   ("§2.8, short tails", ``RankTilt.shortOrders),
   ("§2.8, displacement", ``RankTilt.exteriorAssignment),
   ("§2.8, exterior sum", ``RankTilt.exteriorFiber),
   ("Logarithmic scales", ``RankTilt.pointScales),
   ("Terminal parameters", ``RankTilt.terminalScales),
   ("Small terminal ranks", ``RankTilt.shortScale),
   ("Exterior exponent", ``RankTilt.moveScale),
   ("Terminal generating parameters", ``RankTilt.terminalLoss),
   ("Square-root scale, smooth estimate", ``RankTilt.smoothRoot),
   ("Large degrees, smooth estimate", ``RankTilt.smoothFar),
   ("Rate minimization", ``RankTilt.stationaryProfile),
   ("Sign of the extremal exponent", ``RankTilt.extremeSign),
   ("Square-root scale, envelope", ``RankTilt.rootExponent),
   ("Large degrees, envelope", ``RankTilt.growingExponent),
   ("Large degrees, error bound", ``RankTilt.growingErrors),
   ("Convergence at a fixed multiplier", ``RankTilt.rootApproach),
   ("§3.5, even degree profiles", ``RankTilt.typicalProfiles),
   ("Proposition 8", ``RankTilt.criticalOptimization),
   ("§3.2, numerical threshold", ``RankTilt.criticalBracket)]

meta def solutionResults : List Name :=
  [``RankTiltChallenge.product,
   ``RankTiltChallenge.difference,
   ``RankTiltChallenge.increment,
   ``RankTiltChallenge.corners,
   ``RankTiltChallenge.centered,
   ``RankTiltChallenge.cover,
   ``RankTiltChallenge.normalize,
   ``RankTiltChallenge.rankMoment,
   ``RankTiltChallenge.assignmentBound,
   ``RankTiltChallenge.centeredTests,
   ``RankTiltChallenge.exponentialError,
   ``RankTiltChallenge.mixedEstimate,
   ``RankTiltChallenge.integrateDrift,
   ``RankTiltChallenge.seriesDerivative,
   ``RankTiltChallenge.seriesBounds,
   ``RankTiltChallenge.degreeMeanBounds,
   ``RankTiltChallenge.criticalPoint,
   ``RankTiltChallenge.variational,
   ``RankTiltChallenge.subcritical,
   ``RankTiltChallenge.supercritical,
   ``RankTiltChallenge.independentRanks,
   ``RankTiltChallenge.kernelSum,
   ``RankTiltChallenge.kernelRemainder,
   ``RankTiltChallenge.gainBounds,
   ``RankTiltChallenge.gainRemainder,
   ``RankTiltChallenge.gainMixed,
   ``RankTiltChallenge.normalizer,
   ``RankTiltChallenge.pinBound,
   ``RankTiltChallenge.liveBound,
   ``RankTiltChallenge.starBound,
   ``RankTiltChallenge.displacementEstimate,
   ``RankTiltChallenge.prescribedRanks,
   ``RankTiltChallenge.highDeficit,
   ``RankTiltChallenge.rankCosts,
   ``RankTiltChallenge.pairOscillation,
   ``RankTiltChallenge.pairExchange,
   ``RankTiltChallenge.exteriorCost,
   ``RankTiltChallenge.localComparison,
   ``RankTiltChallenge.pairCorrelation,
   ``RankTiltChallenge.pairSensitivity,
   ``RankTiltChallenge.pairSensitivityMoment,
   ``RankTiltChallenge.uniformKernel,
   ``RankTiltChallenge.pairDrift,
   ``RankTiltChallenge.tripleDrift,
   ``RankTiltChallenge.obstructionExpansion,
   ``RankTiltChallenge.pairErrorSum,
   ``RankTiltChallenge.pairLaw,
   ``RankTiltChallenge.pairCorrectionBound,
   ``RankTiltChallenge.bulkAtScale,
   ``RankTiltChallenge.bulkLimit,
   ``RankTiltChallenge.bernLinear,
   ``RankTiltChallenge.quadraticBound,
   ``RankTiltChallenge.outerBound,
   ``RankTiltChallenge.subsetConditioning,
   ``RankTiltChallenge.rawPairMoment,
   ``RankTiltChallenge.weightedTransfer,
   ``RankTiltChallenge.controlledMass,
   ``RankTiltChallenge.oneMoment,
   ``RankTiltChallenge.smoothUpper,
   ``RankTiltChallenge.truncatedPairLaw,
   ``RankTiltChallenge.trimmedLower,
   ``RankTiltChallenge.levelTail,
   ``RankTiltChallenge.shortOrders,
   ``RankTiltChallenge.exteriorAssignment,
   ``RankTiltChallenge.exteriorFiber,
   ``RankTiltChallenge.pointScales,
   ``RankTiltChallenge.terminalScales,
   ``RankTiltChallenge.shortScale,
   ``RankTiltChallenge.moveScale,
   ``RankTiltChallenge.terminalLoss,
   ``RankTiltChallenge.smoothRoot,
   ``RankTiltChallenge.smoothFar,
   ``RankTiltChallenge.stationaryProfile,
   ``RankTiltChallenge.extremeSign,
   ``RankTiltChallenge.rootExponent,
   ``RankTiltChallenge.growingExponent,
   ``RankTiltChallenge.growingErrors,
   ``RankTiltChallenge.rootApproach,
   ``RankTiltChallenge.typicalProfiles,
   ``RankTiltChallenge.criticalOptimization,
   ``RankTiltChallenge.criticalBracket]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`RankTilt).isPrefixOf m && m != `RankTilt.Challenge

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
