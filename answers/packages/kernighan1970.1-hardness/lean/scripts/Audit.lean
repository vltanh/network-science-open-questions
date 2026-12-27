module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all StrictExchange.AnchorLoss
import all StrictExchange.Arena
import all StrictExchange.Averages
import all StrictExchange.Boundary
import all StrictExchange.Canonical
import all StrictExchange.Capacity
import all StrictExchange.Cells
import all StrictExchange.Centres
import all StrictExchange.Classification
import all StrictExchange.Collisions
import all StrictExchange.Color
import all StrictExchange.Contacts
import all StrictExchange.Counts
import all StrictExchange.Credit
import all StrictExchange.Cross
import all StrictExchange.Cubic
import all StrictExchange.Cycle
import all StrictExchange.Decompose
import all StrictExchange.Defect
import all StrictExchange.Defs
import all StrictExchange.Distances
import all StrictExchange.Encoding
import all StrictExchange.First
import all StrictExchange.Flow
import all StrictExchange.Frequencies
import all StrictExchange.Grid
import all StrictExchange.Groups
import all StrictExchange.Hall
import all StrictExchange.Incidence
import all StrictExchange.Majorities
import all StrictExchange.Margin
import all StrictExchange.Parity
import all StrictExchange.Ports
import all StrictExchange.Recovery
import all StrictExchange.Rigidity
import all StrictExchange.Ring
import all StrictExchange.Roll
import all StrictExchange.Rounding
import all StrictExchange.Sharp
import all StrictExchange.Simulation
import all StrictExchange.Solution
import all StrictExchange.Split
import all StrictExchange.Surface
import all StrictExchange.Tally
import all StrictExchange.Tip
import all StrictExchange.Transport
import all StrictExchange.Transposition
import all StrictExchange.Triangle
import all StrictExchange.Unions
import all StrictExchange.Whole

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("lem:profile", ``StrictExchange.profile),
   ("lem:centres", ``StrictExchange.Design.centres),
   ("lem:align", ``StrictExchange.align),
   ("lem:anchor", ``StrictExchange.anchor_loss),
   ("lem:contacts", ``StrictExchange.Design.contacts),
   ("lem:split", ``StrictExchange.Design.split_gain),
   ("lem:tally", ``StrictExchange.Design.tally_credit),
   ("lem:capacity", ``StrictExchange.Design.capacity),
   ("lem:holes", ``StrictExchange.Design.pair_count),
   ("lem:boundary", ``StrictExchange.Design.boundary),
   ("lem:penalty", ``StrictExchange.Design.penalty),
   ("lem:rigidity", ``StrictExchange.Design.rigid),
   ("lem:exact", ``StrictExchange.Design.exact_gain),
   ("lem:flow", ``StrictExchange.Design.load_flow),
   ("lem:canonical", ``StrictExchange.Design.realizes),
   ("thm:classify", ``StrictExchange.Design.classify),
   ("lem:nearest", ``StrictExchange.nearest),
   ("thm:encode", ``StrictExchange.encode),
   ("lem:round-one", ``StrictExchange.one_round),
   ("lem:round-all", ``StrictExchange.decompose),
   ("lem:two-splits", ``StrictExchange.split_count),
   ("lem:transition", ``StrictExchange.cycle_cost),
   ("lem:paths", ``StrictExchange.total_charge),
   ("lem:margin", ``StrictExchange.site_margin),
   ("thm:rounding", ``StrictExchange.rounded),
   ("lem:lift-cost", ``StrictExchange.lift_cost),
   ("thm:simulation", ``StrictExchange.simulate),
   ("lem:bisection", ``StrictExchange.bisection_cost),
   ("lem:swap", ``StrictExchange.matched_swap),
   ("thm:sharp-round", ``StrictExchange.sharp_rounding),
   ("lem:collision", ``StrictExchange.Design.collision_penalty),
   ("lem:near-fixed", ``StrictExchange.Design.near_fixed),
   ("lem:ports", ``StrictExchange.turn_cost),
   ("lem:charge", ``StrictExchange.Design.wire_gain),
   ("lem:wire-class", ``StrictExchange.Design.wire_decode),
   ("lem:union", ``StrictExchange.connected_union),
   ("thm:recover", ``StrictExchange.recover),
   ("lem:dimensions", ``StrictExchange.dimensions),
   ("thm:cubic", ``StrictExchange.cubic_encode),
   ("thm:first", ``StrictExchange.first_bijection)]

meta def solutionResults : List Name :=
  [``StrictExchangeChallenge.encode,
   ``StrictExchangeChallenge.profile,
   ``StrictExchangeChallenge.simulate,
   ``StrictExchangeChallenge.bisection_cost,
   ``StrictExchangeChallenge.matched_swap,
   ``StrictExchangeChallenge.sharp_rounding,
   ``StrictExchangeChallenge.connected_union,
   ``StrictExchangeChallenge.recover,
   ``StrictExchangeChallenge.dimensions,
   ``StrictExchangeChallenge.cubic_encode,
   ``StrictExchangeChallenge.first_bijection]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`StrictExchange).isPrefixOf m && m != `StrictExchange.Challenge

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
