module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all EdgeOrders.Boundary
import all EdgeOrders.Centered
import all EdgeOrders.Circle
import all EdgeOrders.CircleCuts
import all EdgeOrders.Clique
import all EdgeOrders.CliqueFactor
import all EdgeOrders.CliqueGain
import all EdgeOrders.CliqueProfiles
import all EdgeOrders.CliqueSums
import all EdgeOrders.Comparison
import all EdgeOrders.ConnectedClique
import all EdgeOrders.ConstantCost
import all EdgeOrders.Contact
import all EdgeOrders.Defect
import all EdgeOrders.Deficit
import all EdgeOrders.Defs
import all EdgeOrders.Enumeration
import all EdgeOrders.Expansion
import all EdgeOrders.Extremal
import all EdgeOrders.Factorial
import all EdgeOrders.Fiber
import all EdgeOrders.GainCost
import all EdgeOrders.Graph
import all EdgeOrders.GridDeficit
import all EdgeOrders.GridGain
import all EdgeOrders.GridRatio
import all EdgeOrders.GridScale
import all EdgeOrders.GridStep
import all EdgeOrders.Growing
import all EdgeOrders.Growth
import all EdgeOrders.InnerContact
import all EdgeOrders.LastRank
import all EdgeOrders.LayoutCount
import all EdgeOrders.Lines
import all EdgeOrders.LogLimit
import all EdgeOrders.Maximal
import all EdgeOrders.Model
import all EdgeOrders.Neighborhood
import all EdgeOrders.PairSwitch
import all EdgeOrders.Points
import all EdgeOrders.Prefix
import all EdgeOrders.ProfileLoss
import all EdgeOrders.ProfilePath
import all EdgeOrders.Propagation
import all EdgeOrders.RankPaths
import all EdgeOrders.RootProfiles
import all EdgeOrders.Sampler
import all EdgeOrders.SiteMatrix
import all EdgeOrders.Slots
import all EdgeOrders.Solution
import all EdgeOrders.Swaps
import all EdgeOrders.SwitchCount
import all EdgeOrders.Terminal
import all EdgeOrders.Uniform
import all EdgeOrders.Weights

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("§10, tangent bound", ``EdgeOrders.tangent),
   ("§10, Jensen estimate", ``EdgeOrders.logAverage),
   ("§3, pair expansion", ``EdgeOrders.expansion),
   ("Auxiliary inequality", ``EdgeOrders.absorption),
   ("Lemma 4", ``EdgeOrders.difference),
   ("§4, crossing signs", ``EdgeOrders.cross),
   ("§4, leading order cancellation", ``EdgeOrders.constantMatch),
   ("Proposition 7, mass bound", ``EdgeOrders.success),
   ("Proposition 7", ``EdgeOrders.restart),
   ("§3, inadmissible pairs", ``EdgeOrders.pairPartition),
   ("§3, remaining edges", ``EdgeOrders.remainingLower),
   ("§8, completion probability", ``EdgeOrders.finishBounds),
   ("§8, clique targets", ``EdgeOrders.cliqueCompletion),
   ("§8, terminal likelihood", ``EdgeOrders.terminal),
   ("§3, path comparison", ``EdgeOrders.fullOrder),
   ("§4, one-run mass", ``EdgeOrders.successfulMass),
   ("§4, restart law", ``EdgeOrders.samplerRestart),
   ("§3, centred identity", ``EdgeOrders.centeredCount),
   ("§9, closed neighbourhood", ``EdgeOrders.neighborhood),
   ("§9, degree count", ``EdgeOrders.degreeBound),
   ("§9, generating function", ``EdgeOrders.generating),
   ("§9, exceptional terminals", ``EdgeOrders.terminalBound),
   ("§3, interaction degree", ``EdgeOrders.interactionSize),
   ("§5, endpoint representation", ``EdgeOrders.contactCount),
   ("§5, live interaction", ``EdgeOrders.interactionStar),
   ("§5, moving prescribed ranks", ``EdgeOrders.interactionCost),
   ("§5, cheap blockers", ``EdgeOrders.chargeBudget),
   ("§8, conditioning outside a terminal set", ``EdgeOrders.terminalAverage),
   ("§3, deletion order", ``EdgeOrders.orderRanks),
   ("§3, logarithmic likelihood", ``EdgeOrders.likelihoodOrders),
   ("§5, graph model", ``EdgeOrders.graphModel),
   ("§3, uniform order", ``EdgeOrders.livePair),
   ("§3, uniform order", ``EdgeOrders.liveTriple),
   ("§3, mean forbidden count", ``EdgeOrders.uniformDeficit),
   ("§3, fluctuation identity", ``EdgeOrders.centeredDeficit),
   ("§10, terminal sets", ``EdgeOrders.fiberCard),
   ("§10, conditional evolution", ``EdgeOrders.extendFiber),
   ("§10, loop propagation", ``EdgeOrders.loopStep),
   ("§10, deficit propagation", ``EdgeOrders.deficitStep),
   ("§10, conditional expectation", ``EdgeOrders.conditionalLoops),
   ("§10, conditional expectation", ``EdgeOrders.conditionalDeficit),
   ("Proposition 10", ``EdgeOrders.cliqueLower),
   ("§10, prescribed exterior edge", ``EdgeOrders.boundaryAverage),
   ("§10, maximal terminal sets", ``EdgeOrders.maximalLower),
   ("§10, survival factors", ``EdgeOrders.avoidanceBounds),
   ("§10, mean proportions", ``EdgeOrders.ratioBounds),
   ("§10, earlier steps", ``EdgeOrders.prefixEstimate),
   ("§10, exterior edge", ``EdgeOrders.boundaryPairs),
   ("§10, singular product", ``EdgeOrders.singularFactor),
   ("Pair tilt, line graph", ``EdgeOrders.lineModel),
   ("Pair tilt, forbidden count", ``EdgeOrders.lineDeficit),
   ("§3, enumeration ratio", ``EdgeOrders.gridScale),
   ("§3, deterministic deficit", ``EdgeOrders.gridDeficit),
   ("§3, matching case", ``EdgeOrders.matchingScale),
   ("Truncated exponential moments, contact graph", ``EdgeOrders.siteMatrix),
   ("Truncated exponential moments, fixed size", ``EdgeOrders.subsetAverage),
   ("Smooth upper bound, independent centering", ``EdgeOrders.independentDeficit),
   ("§8, internal endpoint pairs", ``EdgeOrders.innerCharge),
   ("Terminal ranks, largest exceptional time", ``EdgeOrders.endContribution),
   ("Factorial estimate", ``EdgeOrders.factorialWindow),
   ("Generating function, exponential rate", ``EdgeOrders.terminalLog),
   ("Lemma 11", ``EdgeOrders.weightedCount),
   ("§10, singular product", ``EdgeOrders.cliqueFactor),
   ("§10, maximal prefixes", ``EdgeOrders.boundaryGain),
   ("§10, growing residual degrees", ``EdgeOrders.coarseGain),
   ("§10, degree-profile sum", ``EdgeOrders.maximalProfiles),
   ("§10, regular residual graphs", ``EdgeOrders.constantProfile),
   ("§10, logarithmic threshold window", ``EdgeOrders.rootProfiles),
   ("§10, extreme likelihood at growing degrees", ``EdgeOrders.growingProfiles),
   ("§10, exponential failure of pointwise uniformity", ``EdgeOrders.denseProfiles),
   ("§10, clique targets", ``EdgeOrders.connectedClique),
   ("§1, residual law", ``EdgeOrders.targetDraw),
   ("§1, sampler", ``EdgeOrders.oneRun),
   ("Proposition 7", ``EdgeOrders.restartBound),
   ("§1, restarting", ``EdgeOrders.retryLaw)]

meta def solutionResults : List Name :=
  [``EdgeOrdersChallenge.tangent,
   ``EdgeOrdersChallenge.logAverage,
   ``EdgeOrdersChallenge.expansion,
   ``EdgeOrdersChallenge.absorption,
   ``EdgeOrdersChallenge.difference,
   ``EdgeOrdersChallenge.cross,
   ``EdgeOrdersChallenge.constantMatch,
   ``EdgeOrdersChallenge.success,
   ``EdgeOrdersChallenge.restart,
   ``EdgeOrdersChallenge.pairPartition,
   ``EdgeOrdersChallenge.remainingLower,
   ``EdgeOrdersChallenge.finishBounds,
   ``EdgeOrdersChallenge.cliqueCompletion,
   ``EdgeOrdersChallenge.terminal,
   ``EdgeOrdersChallenge.fullOrder,
   ``EdgeOrdersChallenge.successfulMass,
   ``EdgeOrdersChallenge.samplerRestart,
   ``EdgeOrdersChallenge.centeredCount,
   ``EdgeOrdersChallenge.neighborhood,
   ``EdgeOrdersChallenge.degreeBound,
   ``EdgeOrdersChallenge.generating,
   ``EdgeOrdersChallenge.terminalBound,
   ``EdgeOrdersChallenge.interactionSize,
   ``EdgeOrdersChallenge.contactCount,
   ``EdgeOrdersChallenge.interactionStar,
   ``EdgeOrdersChallenge.interactionCost,
   ``EdgeOrdersChallenge.chargeBudget,
   ``EdgeOrdersChallenge.terminalAverage,
   ``EdgeOrdersChallenge.orderRanks,
   ``EdgeOrdersChallenge.likelihoodOrders,
   ``EdgeOrdersChallenge.graphModel,
   ``EdgeOrdersChallenge.livePair,
   ``EdgeOrdersChallenge.liveTriple,
   ``EdgeOrdersChallenge.uniformDeficit,
   ``EdgeOrdersChallenge.centeredDeficit,
   ``EdgeOrdersChallenge.fiberCard,
   ``EdgeOrdersChallenge.extendFiber,
   ``EdgeOrdersChallenge.loopStep,
   ``EdgeOrdersChallenge.deficitStep,
   ``EdgeOrdersChallenge.conditionalLoops,
   ``EdgeOrdersChallenge.conditionalDeficit,
   ``EdgeOrdersChallenge.cliqueLower,
   ``EdgeOrdersChallenge.boundaryAverage,
   ``EdgeOrdersChallenge.maximalLower,
   ``EdgeOrdersChallenge.avoidanceBounds,
   ``EdgeOrdersChallenge.ratioBounds,
   ``EdgeOrdersChallenge.prefixEstimate,
   ``EdgeOrdersChallenge.boundaryPairs,
   ``EdgeOrdersChallenge.singularFactor,
   ``EdgeOrdersChallenge.lineModel,
   ``EdgeOrdersChallenge.lineDeficit,
   ``EdgeOrdersChallenge.gridScale,
   ``EdgeOrdersChallenge.gridDeficit,
   ``EdgeOrdersChallenge.matchingScale,
   ``EdgeOrdersChallenge.siteMatrix,
   ``EdgeOrdersChallenge.subsetAverage,
   ``EdgeOrdersChallenge.independentDeficit,
   ``EdgeOrdersChallenge.innerCharge,
   ``EdgeOrdersChallenge.endContribution,
   ``EdgeOrdersChallenge.factorialWindow,
   ``EdgeOrdersChallenge.terminalLog,
   ``EdgeOrdersChallenge.weightedCount,
   ``EdgeOrdersChallenge.cliqueFactor,
   ``EdgeOrdersChallenge.boundaryGain,
   ``EdgeOrdersChallenge.coarseGain,
   ``EdgeOrdersChallenge.maximalProfiles,
   ``EdgeOrdersChallenge.constantProfile,
   ``EdgeOrdersChallenge.rootProfiles,
   ``EdgeOrdersChallenge.growingProfiles,
   ``EdgeOrdersChallenge.denseProfiles,
   ``EdgeOrdersChallenge.connectedClique,
   ``EdgeOrdersChallenge.targetDraw,
   ``EdgeOrdersChallenge.oneRun,
   ``EdgeOrdersChallenge.restartBound,
   ``EdgeOrdersChallenge.retryLaw]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`EdgeOrders).isPrefixOf m && m != `EdgeOrders.Challenge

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
