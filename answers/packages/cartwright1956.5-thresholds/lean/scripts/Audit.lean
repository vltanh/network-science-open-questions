module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all BalanceThresholds.Bond
import all BalanceThresholds.Bound
import all BalanceThresholds.Bridge
import all BalanceThresholds.Calibration
import all BalanceThresholds.Certificate
import all BalanceThresholds.Cut
import all BalanceThresholds.Cycle
import all BalanceThresholds.Defs
import all BalanceThresholds.Exact
import all BalanceThresholds.Exchange
import all BalanceThresholds.Forest
import all BalanceThresholds.Fundamental
import all BalanceThresholds.Gains
import all BalanceThresholds.Greedy
import all BalanceThresholds.Levels
import all BalanceThresholds.Load
import all BalanceThresholds.Mass
import all BalanceThresholds.Obstruction
import all BalanceThresholds.Packing
import all BalanceThresholds.Parity
import all BalanceThresholds.Positive
import all BalanceThresholds.Repairs
import all BalanceThresholds.Signed
import all BalanceThresholds.Solution
import all BalanceThresholds.Witness

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("thm:unit", ``BalanceThresholds.single_iff_extendible),
   ("lem:difference", ``BalanceThresholds.difference_bound),
   ("cor:rejection", ``BalanceThresholds.rejection_bound),
   ("lem:layers", ``BalanceThresholds.loss_eq),
   ("lem:nested", ``BalanceThresholds.simultaneous),
   ("lem:area", ``BalanceThresholds.area_le),
   ("thm:chain", ``BalanceThresholds.uniform_bound),
   ("thm:factor", ``BalanceThresholds.factor_bound),
   ("prop:cap", ``BalanceThresholds.cap_bound),
   ("thm:sharp", ``BalanceThresholds.sharp),
   ("thm:equivalence", ``BalanceThresholds.factor_iff),
   ("lem:translate", ``BalanceThresholds.Network.translation),
   ("lem:join", ``BalanceThresholds.Network.can_join),
   ("thm:load", ``BalanceThresholds.Network.single_iff_load),
   ("cor:network", ``BalanceThresholds.Network.weighted_iff_load),
   ("lem:span", ``BalanceThresholds.Network.span_pair),
   ("thm:forest", ``BalanceThresholds.Network.single_iff_forest),
   ("lem:cut", ``BalanceThresholds.Network.crosses),
   ("lem:tree", ``BalanceThresholds.Network.fit_acyclic),
   ("lem:flip", ``BalanceThresholds.Network.flip),
   ("thm:signed", ``BalanceThresholds.Network.signed_iff),
   ("cor:congestion", ``BalanceThresholds.Network.weighted_iff_congestion),
   ("lem:calibration", ``BalanceThresholds.calibration),
   ("prop:necessary", ``BalanceThresholds.tight_layer),
   ("prop:sufficient", ``BalanceThresholds.tight_support),
   ("lem:negative", ``BalanceThresholds.Network.one_negative),
   ("thm:bond", ``BalanceThresholds.Network.all_signings),
   ("lem:eliminate", ``BalanceThresholds.eliminate),
   ("lem:disjoint", ``BalanceThresholds.single_of_disjoint),
   ("lem:pair", ``BalanceThresholds.Network.correct_pair),
   ("lem:parity", ``BalanceThresholds.Network.odd_loss),
   ("thm:overlap", ``BalanceThresholds.Network.disjoint_of_single),
   ("thm:exact", ``BalanceThresholds.Network.exact_iff),
   ("lem:even", ``BalanceThresholds.Network.even_iff),
   ("lem:obstruction", ``BalanceThresholds.Network.negative_of_minimal),
   ("cor:cycles", ``BalanceThresholds.Network.exact_iff_cycles),
   ("lem:packing", ``BalanceThresholds.packing),
   ("prop:certificate", ``BalanceThresholds.packed_area),
   ("lem:greedy", ``BalanceThresholds.Network.prefix_forest),
   ("lem:fundamental", ``BalanceThresholds.Network.fundamental_obstruction),
   ("lem:mass", ``BalanceThresholds.mass_capacity),
   ("lem:pay", ``BalanceThresholds.mass_pays),
   ("thm:certified", ``BalanceThresholds.Network.forest_certificate)]

meta def solutionResults : List Name :=
  [``BalanceThresholdsChallenge.single_iff_extendible,
   ``BalanceThresholdsChallenge.calibration,
   ``BalanceThresholdsChallenge.loss_eq,
   ``BalanceThresholdsChallenge.uniform_bound,
   ``BalanceThresholdsChallenge.factor_bound,
   ``BalanceThresholdsChallenge.factor_iff,
   ``BalanceThresholdsChallenge.cap_bound,
   ``BalanceThresholdsChallenge.sharp,
   ``BalanceThresholdsChallenge.tight_layer,
   ``BalanceThresholdsChallenge.tight_support,
   ``BalanceThresholdsChallenge.packed_area,
   ``BalanceThresholdsChallenge.prefix_forest,
   ``BalanceThresholdsChallenge.weighted_iff_load,
   ``BalanceThresholdsChallenge.single_iff_forest,
   ``BalanceThresholdsChallenge.forest_certificate,
   ``BalanceThresholdsChallenge.weighted_iff_congestion,
   ``BalanceThresholdsChallenge.all_signings,
   ``BalanceThresholdsChallenge.exact_iff_cycles]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`BalanceThresholds).isPrefixOf m && m != `BalanceThresholds.Challenge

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
