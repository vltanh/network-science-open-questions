module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all ReceiverTest.Balance
import all ReceiverTest.Calibration
import all ReceiverTest.CellCoupling
import all ReceiverTest.CenteredMoments
import all ReceiverTest.CharTaylor
import all ReceiverTest.Column
import all ReceiverTest.Comparison
import all ReceiverTest.Correction
import all ReceiverTest.CountChange
import all ReceiverTest.CoupledLaw
import all ReceiverTest.Critical
import all ReceiverTest.Defs
import all ReceiverTest.DenseLimit
import all ReceiverTest.DevianceBound
import all ReceiverTest.DirectedDraw
import all ReceiverTest.DyadGain
import all ReceiverTest.DyadLaw
import all ReceiverTest.DyadMean
import all ReceiverTest.Entropy
import all ReceiverTest.Exclusion
import all ReceiverTest.Expansion
import all ReceiverTest.Fit
import all ReceiverTest.FixedMutual
import all ReceiverTest.FluctuationMean
import all ReceiverTest.GaussianCDF
import all ReceiverTest.Geometry
import all ReceiverTest.GraphMargins
import all ReceiverTest.GraphThreshold
import all ReceiverTest.IntegerLog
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
import all ReceiverTest.Normal
import all ReceiverTest.NormalAgreement
import all ReceiverTest.NormalMoments
import all ReceiverTest.NormalWeak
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
import all ReceiverTest.Reference
import all ReceiverTest.SameGraph
import all ReceiverTest.Scale
import all ReceiverTest.ScoreTransfer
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

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Lemma 1(a)", ``ReceiverTest.full),
   ("Lemma 1(b)", ``ReceiverTest.loops),
   ("Lemma 2(a)", ``ReceiverTest.interaction),
   ("Lemma 2(b)", ``ReceiverTest.profile),
   ("Theorem 3(a)", ``ReceiverTest.poissonFit),
   ("Theorem 3(b)", ``ReceiverTest.equalityGain),
   ("Lemma 4(a)", ``ReceiverTest.quadratic),
   ("Lemma 4(b)", ``ReceiverTest.residual),
   ("Lemma 5(a)", ``ReceiverTest.envelope),
   ("Lemma 5(b)", ``ReceiverTest.jump),
   ("Lemma 6(a)", ``ReceiverTest.marginProxy),
   ("Lemma 6(b)", ``ReceiverTest.productSquares),
   ("Lemma 7(a)", ``ReceiverTest.loopless),
   ("Lemma 7(b)", ``ReceiverTest.fixedMargins),
   ("Lemma 8(a)", ``ReceiverTest.logDifference),
   ("Lemma 8(b)", ``ReceiverTest.kernel),
   ("Lemma 8(c)", ``ReceiverTest.strictKernel),
   ("Theorem 9(a)", ``ReceiverTest.compareFit),
   ("Theorem 9(b)", ``ReceiverTest.entropy),
   ("Theorem 9(c)", ``ReceiverTest.likelihoodUpper),
   ("Lemma 10(a)", ``ReceiverTest.poissonMean),
   ("Lemma 10(b)", ``ReceiverTest.projected),
   ("Lemma 11(a)", ``ReceiverTest.endpoints),
   ("Lemma 11(b)", ``ReceiverTest.poissonEndpoints),
   ("Lemma 12(a)", ``ReceiverTest.poissonSlope),
   ("Lemma 12(b)", ``ReceiverTest.poissonUnique),
   ("Lemma 13(a)", ``ReceiverTest.poissonVanish),
   ("Lemma 13(b)", ``ReceiverTest.poissonExpansion),
   ("Lemma 14(a)", ``ReceiverTest.tangent),
   ("Lemma 14(b)", ``ReceiverTest.deviation),
   ("Lemma 14(c)", ``ReceiverTest.mismatch),
   ("Lemma 14(d)", ``ReceiverTest.poissonMismatch),
   ("Theorem 15", ``ReceiverTest.transfer),
   ("Theorem 16(a)", ``ReceiverTest.normalDistance),
   ("Theorem 16(b)", ``ReceiverTest.normalThreshold),
   ("Lemma 17(a)", ``ReceiverTest.logBracket),
   ("Lemma 17(b)", ``ReceiverTest.correction),
   ("Lemma 18", ``ReceiverTest.collisionGain),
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
   ("Forbidden positions", ``ReceiverTest.balanceForbidden),
   ("Fixed mutual pairs", ``ReceiverTest.fixedMutual),
   ("Poisson coupling", ``ReceiverTest.poissonCoupling),
   ("Coupled likelihood estimate", ``ReceiverTest.sparseEstimate),
   ("Main theorem under the score estimates", ``ReceiverTest.graphThreshold),
   ("Theorem A under the score estimates", ``ReceiverTest.graphCritical)]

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
   ``ReceiverTestChallenge.graphCritical]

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
