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
  [("Lemma 1", ``BalanceThresholds.calibration),
   ("Lemma 2", ``BalanceThresholds.loss_eq),
   ("Lemma 3", ``BalanceThresholds.area_le),
   ("Theorem 4", ``BalanceThresholds.single_iff_extendible),
   ("Lemma 5", ``BalanceThresholds.difference_bound),
   ("Corollary 6", ``BalanceThresholds.rejection_bound),
   ("Lemma 7", ``BalanceThresholds.simultaneous),
   ("Theorem 8", ``BalanceThresholds.uniform_bound),
   ("Theorem 9", ``BalanceThresholds.factor_bound),
   ("Proposition 10", ``BalanceThresholds.cap_bound),
   ("Theorem 11", ``BalanceThresholds.sharp),
   ("Theorem 12", ``BalanceThresholds.factor_iff),
   ("Proposition 13", ``BalanceThresholds.tight_layer),
   ("Proposition 14", ``BalanceThresholds.tight_support),
   ("Lemma 15", ``BalanceThresholds.Network.translation),
   ("Lemma 16", ``BalanceThresholds.Network.can_join),
   ("Theorem 17", ``BalanceThresholds.Network.single_iff_load),
   ("Corollary 18", ``BalanceThresholds.Network.weighted_iff_load),
   ("Lemma 19", ``BalanceThresholds.Network.span_pair),
   ("Lemma 20", ``BalanceThresholds.Network.fit_acyclic),
   ("Theorem 21", ``BalanceThresholds.Network.single_iff_forest),
   ("Lemma 22", ``BalanceThresholds.Network.crosses),
   ("Lemma 23", ``BalanceThresholds.Network.flip),
   ("Theorem 24", ``BalanceThresholds.Network.signed_iff),
   ("Corollary 25", ``BalanceThresholds.Network.weighted_iff_congestion),
   ("Lemma 26", ``BalanceThresholds.Network.one_negative),
   ("Theorem 27", ``BalanceThresholds.Network.all_signings),
   ("Lemma 28", ``BalanceThresholds.eliminate),
   ("Lemma 29", ``BalanceThresholds.single_of_disjoint),
   ("Lemma 30", ``BalanceThresholds.Network.correct_pair),
   ("Lemma 31", ``BalanceThresholds.Network.odd_loss),
   ("Theorem 32", ``BalanceThresholds.Network.disjoint_of_single),
   ("Theorem 33", ``BalanceThresholds.Network.exact_iff),
   ("Lemma 34", ``BalanceThresholds.Network.even_iff),
   ("Lemma 35", ``BalanceThresholds.Network.negative_of_minimal),
   ("Corollary 36", ``BalanceThresholds.Network.exact_iff_cycles),
   ("Lemma 37", ``BalanceThresholds.packing),
   ("Proposition 38", ``BalanceThresholds.packed_area),
   ("Lemma 39", ``BalanceThresholds.mass_capacity),
   ("Lemma 40", ``BalanceThresholds.mass_pays),
   ("Lemma 41", ``BalanceThresholds.Network.prefix_forest),
   ("Lemma 42", ``BalanceThresholds.Network.fundamental_obstruction),
   ("Theorem 43", ``BalanceThresholds.Network.forest_certificate)]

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
