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
import all LateClique.Solution
import all LateClique.TailDefs
import all LateClique.TailLaw
import all LateClique.TailRecurrence
import all LateClique.Wormald

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Lemma 1", ``LateClique.eligible),
   ("Lemma 2", ``LateClique.hazard),
   ("Lemma 3", ``LateClique.cutoff),
   ("Lemma 4", ``LateClique.lower),
   ("Theorem 5", ``LateClique.separation),
   ("Lemma 6", ``LateClique.generator),
   ("Lemma 7", ``LateClique.switchBound),
   ("Lemma 8", ``LateClique.tailLimit),
   ("Theorem 9", ``LateClique.terminal),
   ("Theorem 10", ``LateClique.completion),
   ("Theorem 11", ``LateClique.reservation),
   ("Theorem 12", ``LateClique.fixedFinish),
   ("Theorem 13", ``LateClique.cliqueLower),
   ("Theorem 14", ``LateClique.logarithmicLower),
   ("Theorem 15", ``LateClique.wormald),
   ("Theorem 16", ``LateClique.tailLaw),
   ("Theorem 17", ``LateClique.cliqueLimit),
   ("Theorem 18", ``LateClique.tailLower),
   ("Theorem 19", ``LateClique.tailProcess),
   ("Theorem 20", ``LateClique.exposureMean),
   ("Theorem 21", ``LateClique.exposureTail),
   ("Theorem 22", ``LateClique.smallLimit),
   ("Theorem 23", ``LateClique.smallProcess),
   ("Theorem 24", ``LateClique.smallLower),
   ("Theorem 25", ``LateClique.rapidExposure),
   ("Theorem 26", ``LateClique.clockLaw),
   ("Theorem 27", ``LateClique.finishLaw),
   ("Theorem 28", ``LateClique.cutBound),
   ("Theorem 29", ``LateClique.prescribedLaw),
   ("Theorem 30", ``LateClique.tinyLaw),
   ("Theorem 31", ``LateClique.macroscopic),
   ("Theorem 32", ``LateClique.disconnectionLaw),
   ("Theorem 33", ``LateClique.componentMoments),
   ("Theorem 34", ``LateClique.outsideLaw)]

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
   ``LateCliqueChallenge.outsideLaw]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`LateClique).isPrefixOf m && m != `LateClique.Challenge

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
