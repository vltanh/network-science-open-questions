module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all ReceiverTest.Balance
import all ReceiverTest.Calibration
import all ReceiverTest.CalibrationCoupling
import all ReceiverTest.CalibrationPositive
import all ReceiverTest.CalibrationScales
import all ReceiverTest.CellBox
import all ReceiverTest.CellBridge
import all ReceiverTest.CellCentered
import all ReceiverTest.CellCoupling
import all ReceiverTest.CellEstimates
import all ReceiverTest.CellGrad
import all ReceiverTest.CellScalar
import all ReceiverTest.CellTilt
import all ReceiverTest.CellTransport
import all ReceiverTest.CellWeights
import all ReceiverTest.CenteredMoments
import all ReceiverTest.CharTaylor
import all ReceiverTest.Column
import all ReceiverTest.ColumnBlocks
import all ReceiverTest.ColumnCentering
import all ReceiverTest.ColumnCharge
import all ReceiverTest.ColumnCutoff
import all ReceiverTest.ColumnExchange
import all ReceiverTest.ColumnExperiment
import all ReceiverTest.ColumnIncrement
import all ReceiverTest.ColumnIntegrals
import all ReceiverTest.ColumnMGF
import all ReceiverTest.ColumnMoments
import all ReceiverTest.ColumnPoissonTail
import all ReceiverTest.ColumnSmooth
import all ReceiverTest.ColumnTaylor
import all ReceiverTest.ColumnTelescope
import all ReceiverTest.ColumnTransfer
import all ReceiverTest.ColumnVariance
import all ReceiverTest.Comparison
import all ReceiverTest.Correction
import all ReceiverTest.CountChange
import all ReceiverTest.CoupledLaw
import all ReceiverTest.Critical
import all ReceiverTest.Cubic
import all ReceiverTest.CubicField
import all ReceiverTest.CubicHigher
import all ReceiverTest.CubicKernel
import all ReceiverTest.CubicLaw
import all ReceiverTest.CubicLinear
import all ReceiverTest.CubicMean
import all ReceiverTest.CubicMoments
import all ReceiverTest.CubicProduct
import all ReceiverTest.CubicResample
import all ReceiverTest.CubicShift
import all ReceiverTest.CubicVariance
import all ReceiverTest.Defs
import all ReceiverTest.DenseCell
import all ReceiverTest.DenseDefs
import all ReceiverTest.DenseEntropy
import all ReceiverTest.DenseFit
import all ReceiverTest.DenseGrid
import all ReceiverTest.DenseHigh
import all ReceiverTest.DenseLimit
import all ReceiverTest.DenseProxy
import all ReceiverTest.DenseQuadratic
import all ReceiverTest.DenseScales
import all ReceiverTest.DenseSetup
import all ReceiverTest.DenseTransport
import all ReceiverTest.DevianceBound
import all ReceiverTest.DirectedDraw
import all ReceiverTest.DyadGain
import all ReceiverTest.DyadLaw
import all ReceiverTest.DyadMean
import all ReceiverTest.EmptyEvent
import all ReceiverTest.Entropy
import all ReceiverTest.Exclusion
import all ReceiverTest.Expansion
import all ReceiverTest.Fit
import all ReceiverTest.FixedMutual
import all ReceiverTest.FluctuationMean
import all ReceiverTest.GaussianCDF
import all ReceiverTest.Geometry
import all ReceiverTest.GoodDirection
import all ReceiverTest.GoodEnergy
import all ReceiverTest.GoodExponential
import all ReceiverTest.GoodFit
import all ReceiverTest.GoodKernel
import all ReceiverTest.GoodMargins
import all ReceiverTest.GoodMutual
import all ReceiverTest.GoodProbability
import all ReceiverTest.GoodSetting
import all ReceiverTest.GraphMargins
import all ReceiverTest.GraphThreshold
import all ReceiverTest.IntegerLog
import all ReceiverTest.IsolateBernoulli
import all ReceiverTest.IsolateComparison
import all ReceiverTest.IsolateCorrection
import all ReceiverTest.IsolateEmpty
import all ReceiverTest.IsolateLower
import all ReceiverTest.IsolateMargins
import all ReceiverTest.IsolateMatching
import all ReceiverTest.IsolateMatchingLimit
import all ReceiverTest.IsolatePenalty
import all ReceiverTest.IsolateProduct
import all ReceiverTest.IsolateRectangle
import all ReceiverTest.KnownCriterion
import all ReceiverTest.Kolmogorov
import all ReceiverTest.LockedFit
import all ReceiverTest.LogError
import all ReceiverTest.LogSeries
import all ReceiverTest.MassSwap
import all ReceiverTest.MatrixPoisson
import all ReceiverTest.Mismatch
import all ReceiverTest.MismatchBound
import all ReceiverTest.MomentSums
import all ReceiverTest.MutualMean
import all ReceiverTest.Network
import all ReceiverTest.NoCollision
import all ReceiverTest.Normal
import all ReceiverTest.NormalAgreement
import all ReceiverTest.NormalMoments
import all ReceiverTest.NormalScale
import all ReceiverTest.NormalWeak
import all ReceiverTest.PluginBounds
import all ReceiverTest.PluginCriterion
import all ReceiverTest.PluginDegree
import all ReceiverTest.PluginDerivative
import all ReceiverTest.PluginLarge
import all ReceiverTest.PluginResidual
import all ReceiverTest.PluginScale
import all ReceiverTest.PluginTails
import all ReceiverTest.PluginTaylor
import all ReceiverTest.Pointwise
import all ReceiverTest.Poisson
import all ReceiverTest.PoissonGate
import all ReceiverTest.PoissonNormal
import all ReceiverTest.PoissonTotal
import all ReceiverTest.PoissonVariance
import all ReceiverTest.ProductBlocks
import all ReceiverTest.Profile
import all ReceiverTest.ProfileLower
import all ReceiverTest.ProfileSum
import all ReceiverTest.ProfileUpper
import all ReceiverTest.ProfileValue
import all ReceiverTest.ProjectedChar
import all ReceiverTest.ProjectedLimits
import all ReceiverTest.ProjectedMoments
import all ReceiverTest.ProjectedNormal
import all ReceiverTest.ProjectedSeries
import all ReceiverTest.ProjectedThird
import all ReceiverTest.ProxyFits
import all ReceiverTest.RareChar
import all ReceiverTest.RareCollision
import all ReceiverTest.RareDoubles
import all ReceiverTest.RareEvents
import all ReceiverTest.RareFactorial
import all ReceiverTest.RareFilter
import all ReceiverTest.RareMatching
import all ReceiverTest.RarePoisson
import all ReceiverTest.RareProjection
import all ReceiverTest.RareSamples
import all ReceiverTest.RareScale
import all ReceiverTest.RareTotal
import all ReceiverTest.RareTransfer
import all ReceiverTest.Reference
import all ReceiverTest.SameGraph
import all ReceiverTest.Scale
import all ReceiverTest.ScoreBlocks
import all ReceiverTest.ScoreCLT
import all ReceiverTest.ScoreCoercivity
import all ReceiverTest.ScoreCoordinates
import all ReceiverTest.ScoreDesign
import all ReceiverTest.ScoreDiagonal
import all ReceiverTest.ScoreExchange
import all ReceiverTest.ScoreExperiment
import all ReceiverTest.ScoreFrame
import all ReceiverTest.ScoreGaussian
import all ReceiverTest.ScoreMixture
import all ReceiverTest.ScoreMoments
import all ReceiverTest.ScoreTransfer
import all ReceiverTest.ScoreWaves
import all ReceiverTest.Slope
import all ReceiverTest.Solution
import all ReceiverTest.Sparse
import all ReceiverTest.SparseEstimate
import all ReceiverTest.SparseLimit
import all ReceiverTest.SparseScale
import all ReceiverTest.Stochastic
import all ReceiverTest.SwapEstimate
import all ReceiverTest.TailControl
import all ReceiverTest.Threshold
import all ReceiverTest.ThresholdNormal
import all ReceiverTest.ThresholdSmall
import all ReceiverTest.Transport
import all ReceiverTest.Unique
import all ReceiverTest.VarianceContinuous
import all ReceiverTest.Wilks

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Lemma 1(a)", ``ReceiverTest.full),
   ("Lemma 1(b)", ``ReceiverTest.loops),
   ("Lemma 5(a)", ``ReceiverTest.interaction),
   ("Lemma 5(b)", ``ReceiverTest.profile),
   ("Theorem 7(a)", ``ReceiverTest.poissonFit),
   ("Theorem 7(b)", ``ReceiverTest.equalityGain),
   ("Lemma 8(a)", ``ReceiverTest.quadratic),
   ("Lemma 8(b)", ``ReceiverTest.residual),
   ("Lemma 9(a)", ``ReceiverTest.envelope),
   ("Lemma 9(b)", ``ReceiverTest.jump),
   ("Lemma 13(a)", ``ReceiverTest.marginProxy),
   ("Lemma 13(b)", ``ReceiverTest.productSquares),
   ("Lemma 14(a)", ``ReceiverTest.loopless),
   ("Lemma 14(b)", ``ReceiverTest.fixedMargins),
   ("Lemma 15(a)", ``ReceiverTest.logDifference),
   ("Lemma 15(b)", ``ReceiverTest.kernel),
   ("Lemma 15(c)", ``ReceiverTest.strictKernel),
   ("Theorem 16(a)", ``ReceiverTest.compareFit),
   ("Theorem 16(b)", ``ReceiverTest.entropy),
   ("Theorem 16(c)", ``ReceiverTest.likelihoodUpper),
   ("Lemma 19(a)", ``ReceiverTest.poissonMean),
   ("Lemma 19(b)", ``ReceiverTest.projected),
   ("Lemma 20(a)", ``ReceiverTest.endpoints),
   ("Lemma 20(b)", ``ReceiverTest.poissonEndpoints),
   ("Lemma 21(a)", ``ReceiverTest.poissonSlope),
   ("Lemma 21(b)", ``ReceiverTest.poissonUnique),
   ("Lemma 22(a)", ``ReceiverTest.poissonVanish),
   ("Lemma 22(b)", ``ReceiverTest.poissonExpansion),
   ("Lemma 24(a)", ``ReceiverTest.tangent),
   ("Lemma 24(b)", ``ReceiverTest.deviation),
   ("Lemma 24(c)", ``ReceiverTest.mismatch),
   ("Lemma 24(d)", ``ReceiverTest.poissonMismatch),
   ("Theorem 26", ``ReceiverTest.transfer),
   ("Theorem 27(a)", ``ReceiverTest.normalDistance),
   ("Theorem 27(b)", ``ReceiverTest.normalThreshold),
   ("Lemma 29(a)", ``ReceiverTest.logBracket),
   ("Lemma 29(b)", ``ReceiverTest.correction),
   ("Lemma 31", ``ReceiverTest.collisionGain),
   ("Finite likelihood bound", ``ReceiverTest.finiteGain),
   ("Mean degree formula", ``ReceiverTest.degreeFormula),
   ("Mean degree comparison", ``ReceiverTest.degreeComparison),
   ("Deviance remainder", ``ReceiverTest.devianceTaylor),
   ("Variance limits", ``ReceiverTest.varianceLimits),
   ("Reference limit", ``ReceiverTest.chiNormal),
   ("Independent column limit", ``ReceiverTest.independentNormal),
   ("Positive degree limit", ``ReceiverTest.receiverNormal),
   ("Vanishing degree limit", ``ReceiverTest.vanishingDegree),
   ("Main theorem under the array estimates", ``ReceiverTest.receiverThreshold),
   ("Theorem A under the array estimates", ``ReceiverTest.criticalLaw),
   ("Lemma 17", ``ReceiverTest.balanceForbidden),
   ("Lemma 18", ``ReceiverTest.fixedMutual),
   ("Lemma 11", ``ReceiverTest.poissonCoupling),
   ("Coupled likelihood estimate", ``ReceiverTest.sparseEstimate),
   ("Main theorem under the score estimates", ``ReceiverTest.graphThreshold),
   ("Theorem A under the score estimates", ``ReceiverTest.graphCritical),
   ("Lemma 3", ``ReceiverTest.Cubic.cubicMoment),
   ("Lemma 2", ``ReceiverTest.scoreCharacteristic),
   ("Lemma 12", ``ReceiverTest.columnCentering),
   ("Lemma 10", ``ReceiverTest.likelihoodExpansion),
   ("Corollary 28", ``ReceiverTest.scoreBounds),
   ("Main theorem", ``ReceiverTest.wilksCriterion),
   ("Theorem A", ``ReceiverTest.criticalWindow),
   ("Lemma 19", ``ReceiverTest.projectedMoments),
   ("Lemma 23", ``ReceiverTest.projectedLimits),
   ("Theorem 25", ``ReceiverTest.poissonKnownNormal),
   ("Theorem 25", ``ReceiverTest.poissonProjectedNormal),
   ("Lemma 30", ``ReceiverTest.isolateCorrection),
   ("Lemma 32", ``ReceiverTest.matchingLimit),
   ("Theorem B", ``ReceiverTest.knownCriterion),
   ("Theorem B", ``ReceiverTest.pluginCriterion),
   ("Theorem C", ``ReceiverTest.collisionLaw),
   ("Theorem C", ``ReceiverTest.matchingLaw),
   ("Lemma 4", ``ReceiverTest.Dense.goodProbability),
   ("Lemma 6", ``ReceiverTest.Dense.profile_bound),
   ("Lemma 6", ``ReceiverTest.Dense.quadratic_bound),
   ("Corollary 28", ``ReceiverTest.dense_reduction),
   ("Corollary 28", ``ReceiverTest.dense_normal)]

meta def solutionResults : List Name :=
  [``ReceiverTestChallenge.full,
   ``ReceiverTestChallenge.loops,
   ``ReceiverTestChallenge.interaction,
   ``ReceiverTestChallenge.profile,
   ``ReceiverTestChallenge.poissonFit,
   ``ReceiverTestChallenge.equalityGain,
   ``ReceiverTestChallenge.quadratic,
   ``ReceiverTestChallenge.residual,
   ``ReceiverTestChallenge.envelope,
   ``ReceiverTestChallenge.jump,
   ``ReceiverTestChallenge.marginProxy,
   ``ReceiverTestChallenge.productSquares,
   ``ReceiverTestChallenge.loopless,
   ``ReceiverTestChallenge.fixedMargins,
   ``ReceiverTestChallenge.logDifference,
   ``ReceiverTestChallenge.kernel,
   ``ReceiverTestChallenge.strictKernel,
   ``ReceiverTestChallenge.compareFit,
   ``ReceiverTestChallenge.entropy,
   ``ReceiverTestChallenge.likelihoodUpper,
   ``ReceiverTestChallenge.poissonMean,
   ``ReceiverTestChallenge.projected,
   ``ReceiverTestChallenge.endpoints,
   ``ReceiverTestChallenge.poissonEndpoints,
   ``ReceiverTestChallenge.poissonSlope,
   ``ReceiverTestChallenge.poissonUnique,
   ``ReceiverTestChallenge.poissonVanish,
   ``ReceiverTestChallenge.poissonExpansion,
   ``ReceiverTestChallenge.tangent,
   ``ReceiverTestChallenge.deviation,
   ``ReceiverTestChallenge.mismatch,
   ``ReceiverTestChallenge.poissonMismatch,
   ``ReceiverTestChallenge.transfer,
   ``ReceiverTestChallenge.normalDistance,
   ``ReceiverTestChallenge.normalThreshold,
   ``ReceiverTestChallenge.logBracket,
   ``ReceiverTestChallenge.correction,
   ``ReceiverTestChallenge.collisionGain,
   ``ReceiverTestChallenge.finiteGain,
   ``ReceiverTestChallenge.degreeFormula,
   ``ReceiverTestChallenge.degreeComparison,
   ``ReceiverTestChallenge.devianceTaylor,
   ``ReceiverTestChallenge.varianceLimits,
   ``ReceiverTestChallenge.chiNormal,
   ``ReceiverTestChallenge.independentNormal,
   ``ReceiverTestChallenge.receiverNormal,
   ``ReceiverTestChallenge.vanishingDegree,
   ``ReceiverTestChallenge.receiverThreshold,
   ``ReceiverTestChallenge.criticalLaw,
   ``ReceiverTestChallenge.balanceForbidden,
   ``ReceiverTestChallenge.fixedMutual,
   ``ReceiverTestChallenge.poissonCoupling,
   ``ReceiverTestChallenge.sparseEstimate,
   ``ReceiverTestChallenge.graphThreshold,
   ``ReceiverTestChallenge.graphCritical,
   ``ReceiverTestChallenge.cubicMoment,
   ``ReceiverTestChallenge.scoreCharacteristic,
   ``ReceiverTestChallenge.columnCentering,
   ``ReceiverTestChallenge.likelihoodExpansion,
   ``ReceiverTestChallenge.scoreBounds,
   ``ReceiverTestChallenge.wilksCriterion,
   ``ReceiverTestChallenge.criticalWindow,
   ``ReceiverTestChallenge.projectedMoments,
   ``ReceiverTestChallenge.projectedLimits,
   ``ReceiverTestChallenge.poissonKnownNormal,
   ``ReceiverTestChallenge.poissonProjectedNormal,
   ``ReceiverTestChallenge.isolateCorrection,
   ``ReceiverTestChallenge.matchingLimit,
   ``ReceiverTestChallenge.knownCriterion,
   ``ReceiverTestChallenge.pluginCriterion,
   ``ReceiverTestChallenge.collisionLaw,
   ``ReceiverTestChallenge.matchingLaw]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`ReceiverTest).isPrefixOf m && m != `ReceiverTest.Challenge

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
