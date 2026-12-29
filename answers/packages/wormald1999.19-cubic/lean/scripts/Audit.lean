module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all LateClique.Clock
import all LateClique.Cut
import all LateClique.Defs
import all LateClique.Lower
import all LateClique.Product
import all LateClique.Attenuation
import all LateClique.Clique
import all LateClique.Completion
import all LateClique.Join
import all LateClique.Partial
import all LateClique.Potential
import all LateClique.Process
import all LateClique.Reservation
import all LateClique.Run
import all LateClique.Allowance
import all LateClique.Charge
import all LateClique.Enclosure
import all LateClique.Incidence
import all LateClique.Rising
import all LateClique.Correction
import all LateClique.StateDefs
import all LateClique.State
import all LateClique.Transition
import all LateClique.Sectors
import all LateClique.Identification
import all LateClique.ExposureDefs
import all LateClique.Poisson
import all LateClique.Stage
import all LateClique.Mass
import all LateClique.Root
import all LateClique.Tilt
import all LateClique.Exposure
import all LateClique.SmallDefs
import all LateClique.SmallState
import all LateClique.SmallLimit
import all LateClique.SmallProcess
import all LateClique.SmallLower
import all LateClique.Track
import all LateClique.LastMass
import all LateClique.LastBounds
import all LateClique.Survival
import all LateClique.Population
import all LateClique.Window
import all LateClique.Arrival
import all LateClique.Duration
import all LateClique.ClockLaw
import all LateClique.ComponentDefs
import all LateClique.Cutoff
import all LateClique.ExactStage
import all LateClique.Loss
import all LateClique.TimeScale
import all LateClique.InitialLoss
import all LateClique.SplitGraph
import all LateClique.Exterior
import all LateClique.Interleave
import all LateClique.Envelope
import all LateClique.Anchor
import all LateClique.Isolation
import all LateClique.Endpoint
import all LateClique.Continuation
import all LateClique.InterleavingError
import all LateClique.TerminalError
import all LateClique.CostComparison
import all LateClique.ComponentBounds
import all LateClique.ComponentLimit
import all LateClique.ComponentLaw
import all LateClique.DisconnectionDefs
import all LateClique.Slot
import all LateClique.Occupancy
import all LateClique.Updates
import all LateClique.BlockMass
import all LateClique.Past
import all LateClique.PrefixMean
import all LateClique.CompareMass
import all LateClique.Shuffle
import all LateClique.Profiles
import all LateClique.Pairs
import all LateClique.Visits
import all LateClique.Encode
import all LateClique.Tally
import all LateClique.Witnesses
import all LateClique.Score
import all LateClique.ScoreBounds
import all LateClique.ScoreStep
import all LateClique.Alignment
import all LateClique.SparseWindow
import all LateClique.Mixing
import all LateClique.LowPatterns
import all LateClique.MacroCost
import all LateClique.Macro
import all LateClique.Stopped
import all LateClique.Pullback
import all LateClique.SmallCut
import all LateClique.Sides
import all LateClique.Counts
import all LateClique.Leading
import all LateClique.CutRate
import all LateClique.Medium
import all LateClique.RemainderLimit
import all LateClique.SuccessLimit
import all LateClique.RegularDisconnection
import all LateClique.Disconnection
import all LateClique.MomentDefs
import all LateClique.Labels
import all LateClique.Packing
import all LateClique.Unpack
import all LateClique.OccurrenceMean
import all LateClique.ComponentMoments
import all LateClique.OutsideDefs
import all LateClique.OutsideGeometry
import all LateClique.Records
import all LateClique.OutsideLabel
import all LateClique.OutsideLimit
import all LateClique.OutsideLaw
import all LateClique.OutsideConditional
import all LateClique.Solution
import all LateClique.TailDefs
import all LateClique.TailLaw
import all LateClique.TailRecurrence
import all LateClique.Wormald
import all LateClique.CubicConstant
import all LateClique.Deletion
import all LateClique.HistoryComparison
import all LateClique.HistoryCount
import all LateClique.HistoryDefs
import all LateClique.HistoryLabels
import all LateClique.HistoryLaw
import all LateClique.HistoryLimit
import all LateClique.HistoryPrice
import all LateClique.HistoryShape
import all LateClique.HistoryTests
import all LateClique.HistoryTransfer
import all LateClique.Marked
import all LateClique.NumericCertificate
import all LateClique.NumericClasses
import all LateClique.NumericDual
import all LateClique.NumericLimit
import all LateClique.NumericPolynomial
import all LateClique.NumericPrefix
import all LateClique.NumericScale
import all LateClique.RankAsymptotic
import all LateClique.RankCredit
import all LateClique.RankMedian
import all LateClique.RankSource
import all LateClique.Reinsert
import all LateClique.ScheduleAtoms
import all LateClique.ScheduleMass
import all LateClique.ScheduleRecursion
import all LateClique.ScheduleTests
import all LateClique.TerminalMix
import all LateClique.TimedSites
import all LateClique.TimedTransfer
import all LateClique.TimingDefs
import all LateClique.TimingLaw
import all LateClique.FinalSpan

import all LastCycles.Average
import all LastCycles.BinCost
import all LastCycles.BinGeometry
import all LastCycles.BinSum
import all LastCycles.BirthRate
import all LastCycles.BlankProfile
import all LastCycles.Bonferroni
import all LastCycles.Boundary
import all LastCycles.Bulk
import all LastCycles.Capacity
import all LastCycles.Catalan
import all LastCycles.CatalanCut
import all LastCycles.Charges
import all LastCycles.Conditional
import all LastCycles.ConditionalMass
import all LastCycles.Contacts
import all LastCycles.CountDefs
import all LastCycles.Damping
import all LastCycles.Defs
import all LastCycles.Draw
import all LastCycles.Dynamics
import all LastCycles.EarlyError
import all LastCycles.EdgeCost
import all LastCycles.EdgePrice
import all LastCycles.EdgeStep
import all LastCycles.EdgeWindow
import all LastCycles.EmbeddingLaw
import all LastCycles.Energy
import all LastCycles.Envelope
import all LastCycles.Falling
import all LastCycles.FlowScale
import all LastCycles.Forest
import all LastCycles.ForestLimit
import all LastCycles.Fund
import all LastCycles.Hits
import all LastCycles.InitialScale
import all LastCycles.IntegrateTail
import all LastCycles.Intensities
import all LastCycles.Interpolation
import all LastCycles.LateFirst
import all LastCycles.LateMixed
import all LastCycles.LimitDefs
import all LastCycles.LinearFlow
import all LastCycles.Lists
import all LastCycles.LossRate
import all LastCycles.MassMoment
import all LastCycles.MixedLimit
import all LastCycles.ODE
import all LastCycles.OpenPerimeter
import all LastCycles.Orbit
import all LastCycles.Overlap
import all LastCycles.PackingCount
import all LastCycles.Packs
import all LastCycles.PatSum
import all LastCycles.PatternLimit
import all LastCycles.PointMass
import all LastCycles.PoissonAsymptotic
import all LastCycles.PoissonMoments
import all LastCycles.PoissonPrice
import all LastCycles.PopulationDrift
import all LastCycles.PositiveFlow
import all LastCycles.Potential
import all LastCycles.Prefix
import all LastCycles.Presence
import all LastCycles.Products
import all LastCycles.ProfileIntegral
import all LastCycles.RecordSum
import all LastCycles.Records
import all LastCycles.Roots
import all LastCycles.Rotation
import all LastCycles.RunPrefix
import all LastCycles.Sieve
import all LastCycles.Slices
import all LastCycles.SmoothWeight
import all LastCycles.SpanBound
import all LastCycles.SquareError
import all LastCycles.StoppingLevel
import all LastCycles.Strand
import all LastCycles.StrandCut
import all LastCycles.Thaw
import all LastCycles.TotalSize
import all LastCycles.Trace
import all LastCycles.TraceLaws
import all LastCycles.Transport
import all LastCycles.TupleCount
import all LastCycles.Uniform
import all LastCycles.UniqueFlow
import all LastCycles.Variation
import all LastCycles.VertexCost
import all LastCycles.VertexStep
import all LastCycles.Violation
import all LastCycles.WeightedTravel
import all LastCycles.Witness
import all LastCycles.Solution

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Theorem 1", ``LateClique.disconnectionLaw),
   ("Theorem 2", ``LateClique.prescribedLaw),
   ("Corollary 3", ``LateClique.componentMoments),
   ("Proposition 4", ``LateClique.tinyLaw),
   ("Theorem 5", ``LateClique.outsideLaw),
   ("Corollary 6", ``LateClique.conditionedOutside),
   ("Theorem 7", ``LateClique.historyLaw),
   ("Theorem 8", ``LateClique.disconnectedHistoryLaw),
   ("Lemma 9", ``LateClique.terminal),
   ("Lemma 10", ``LateClique.completion),
   ("Lemma 11", ``LateClique.reservation),
   ("Corollary 12", ``LateClique.fixedFinish),
   ("Proposition 13", ``LateClique.cliqueLower),
   ("Proposition 14", ``LateClique.logarithmicLower),
   ("Corollary 15", ``LateClique.wormald),
   ("Lemma 16", ``LateClique.exposureMean),
   ("Lemma 17", ``LateClique.exposureTail),
   ("Corollary 18", ``LateClique.rapidExposure),
   ("Proposition 19", ``LateClique.clockLaw),
   ("Corollary 20", ``LateClique.finishLaw),
   ("Proposition 21", ``LateClique.cutBound),
   ("Proposition 22", ``LateClique.macroscopic),
   ("Lemma 23", ``LateClique.tailProcess),
   ("Proposition 24", ``LateClique.tailLaw),
   ("Corollary 25", ``LateClique.cliqueLimit),
   ("Proposition 26", ``LateClique.tailLower),
   ("Lemma 27", ``LateClique.smallProcess),
   ("Corollary 28", ``LateClique.smallLimit),
   ("Corollary 29", ``LateClique.smallLower),
   ("Proposition 30", ``LateClique.scheduleLaw),
   ("Proposition 31", ``LateClique.rankTail),
   ("Corollary 32", ``LateClique.meanRank),
   ("Corollary 33", ``LateClique.cliqueTiming),
   ("Proposition 34", ``LateClique.cubicConstant),
   ("Corollary 35", ``LateClique.cubicMedian),
   ("Corollary 36", ``LateClique.finalSpanLaw),
   ("Theorem 1", ``LastCycles.boundedMoments),
   ("Theorem 2", ``LastCycles.lateMean),
   ("Corollary 3", ``LastCycles.lateMoments),
   ("Corollary 4", ``LastCycles.conditionedMoments),
   ("Proposition 5", ``LastCycles.flowExists),
   ("Theorem 6", ``LastCycles.patternLimit),
   ("Theorem 7", ``LastCycles.poissonMoments),
   ("Theorem 8", ``LastCycles.poissonLaw),
   ("Theorem 9", ``LastCycles.boundaryMean),
   ("Theorem 10", ``LastCycles.catalanTail)]

meta def solutionResults : List Name :=
  [``LateCliqueChallenge.eligible,
   ``LateCliqueChallenge.hazard,
   ``LateCliqueChallenge.cutoff,
   ``LateCliqueChallenge.lower,
   ``LateCliqueChallenge.separation,
   ``LateCliqueChallenge.generator,
   ``LateCliqueChallenge.switchBound,
   ``LateCliqueChallenge.tailLimit,
   ``LateCliqueChallenge.terminal,
   ``LateCliqueChallenge.completion,
   ``LateCliqueChallenge.reservation,
   ``LateCliqueChallenge.fixedFinish,
   ``LateCliqueChallenge.cliqueLower,
   ``LateCliqueChallenge.logarithmicLower,
   ``LateCliqueChallenge.wormald,
   ``LateCliqueChallenge.tailLaw,
   ``LateCliqueChallenge.cliqueLimit,
   ``LateCliqueChallenge.tailLower,
   ``LateCliqueChallenge.tailProcess,
   ``LateCliqueChallenge.exposureMean,
   ``LateCliqueChallenge.exposureTail,
   ``LateCliqueChallenge.smallLimit,
   ``LateCliqueChallenge.smallProcess,
   ``LateCliqueChallenge.smallLower,
   ``LateCliqueChallenge.rapidExposure,
   ``LateCliqueChallenge.clockLaw,
   ``LateCliqueChallenge.finishLaw,
   ``LateCliqueChallenge.cutBound,
   ``LateCliqueChallenge.prescribedLaw,
   ``LateCliqueChallenge.tinyLaw,
   ``LateCliqueChallenge.macroscopic,
   ``LateCliqueChallenge.disconnectionLaw,
   ``LateCliqueChallenge.componentMoments,
   ``LateCliqueChallenge.outsideLaw,
   ``LateCliqueChallenge.conditionedOutside,
   ``LateCliqueChallenge.cubicConstant,
   ``LateCliqueChallenge.scheduleLaw,
   ``LateCliqueChallenge.rankTail,
   ``LateCliqueChallenge.historyLaw,
   ``LateCliqueChallenge.meanRank,
   ``LateCliqueChallenge.disconnectedHistoryLaw,
   ``LateCliqueChallenge.cliqueTiming,
   ``LateCliqueChallenge.cubicMedian,
   ``LateCliqueChallenge.finalSpanLaw,
   ``LastCyclesChallenge.boundedMoments,
   ``LastCyclesChallenge.lateMean,
   ``LastCyclesChallenge.lateMoments,
   ``LastCyclesChallenge.conditionedMoments,
   ``LastCyclesChallenge.flowExists,
   ``LastCyclesChallenge.patternLimit,
   ``LastCyclesChallenge.poissonMoments,
   ``LastCyclesChallenge.poissonLaw,
   ``LastCyclesChallenge.boundaryMean,
   ``LastCyclesChallenge.catalanTail]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  ((`LateClique).isPrefixOf m && m != `LateClique.Challenge) ||
    ((`LastCycles).isPrefixOf m && m != `LastCycles.Challenge)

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
