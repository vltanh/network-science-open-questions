module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper
   at 0d03686b5abc473a871dae2662fafb7de110be9e (Apache-2.0). -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all BalancedExchange.Advance
import all BalancedExchange.Alignment
import all BalancedExchange.Allocation
import all BalancedExchange.ArcSum
import all BalancedExchange.Balance
import all BalancedExchange.Bands
import all BalancedExchange.Bicolor
import all BalancedExchange.Binary
import all BalancedExchange.BlankSet
import all BalancedExchange.Bridge
import all BalancedExchange.Charge
import all BalancedExchange.Circuits
import all BalancedExchange.Clients
import all BalancedExchange.Colors
import all BalancedExchange.Conditions
import all BalancedExchange.Cost
import all BalancedExchange.Defs
import all BalancedExchange.Departures
import all BalancedExchange.Distance
import all BalancedExchange.Distant
import all BalancedExchange.EdgeScore
import all BalancedExchange.Equity
import all BalancedExchange.Fill
import all BalancedExchange.Force
import all BalancedExchange.Forced
import all BalancedExchange.ForcedRows
import all BalancedExchange.Fork
import all BalancedExchange.Gates
import all BalancedExchange.Grouping
import all BalancedExchange.Incidences
import all BalancedExchange.Insertion
import all BalancedExchange.Laminar
import all BalancedExchange.LayerMove
import all BalancedExchange.LayerScore
import all BalancedExchange.Layouts
import all BalancedExchange.LevelCost
import all BalancedExchange.LevelSize
import all BalancedExchange.LinkedPairs
import all BalancedExchange.Marginal
import all BalancedExchange.Matching
import all BalancedExchange.MergedLoads
import all BalancedExchange.Metric
import all BalancedExchange.Middle
import all BalancedExchange.Nested
import all BalancedExchange.Network
import all BalancedExchange.Obligations
import all BalancedExchange.Occupancy
import all BalancedExchange.Optimal
import all BalancedExchange.Order
import all BalancedExchange.PairCycle
import all BalancedExchange.PairRadius
import all BalancedExchange.PairRules
import all BalancedExchange.Pairing
import all BalancedExchange.Pairs
import all BalancedExchange.PatchBound
import all BalancedExchange.Patches
import all BalancedExchange.Paths
import all BalancedExchange.Permutations
import all BalancedExchange.Phases
import all BalancedExchange.Pieces
import all BalancedExchange.Pool
import all BalancedExchange.PoolCost
import all BalancedExchange.PoolEquity
import all BalancedExchange.PoolRadius
import all BalancedExchange.Price
import all BalancedExchange.Profile
import all BalancedExchange.Proximity
import all BalancedExchange.Quartet
import all BalancedExchange.QuotaCost
import all BalancedExchange.Radius
import all BalancedExchange.Rates
import all BalancedExchange.Realize
import all BalancedExchange.Regions
import all BalancedExchange.Removal
import all BalancedExchange.RenameVertices
import all BalancedExchange.Rotation
import all BalancedExchange.Routing
import all BalancedExchange.RowMinimum
import all BalancedExchange.RowMoves
import all BalancedExchange.SharpGap
import all BalancedExchange.SharpRadius
import all BalancedExchange.Shift
import all BalancedExchange.Short
import all BalancedExchange.Similarity
import all BalancedExchange.Slots
import all BalancedExchange.Solution
import all BalancedExchange.Special
import all BalancedExchange.Splits
import all BalancedExchange.Spread
import all BalancedExchange.Stability
import all BalancedExchange.StairPrice
import all BalancedExchange.Stairs
import all BalancedExchange.Surplus
import all BalancedExchange.Swap
import all BalancedExchange.Tariff
import all BalancedExchange.TradeGap
import all BalancedExchange.Unpool
import all BalancedExchange.Walk

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) := []

meta def paperResults : List (String × Name) :=
  [("Lemma 1", ``BalancedExchange.root),
   ("Lemma 2", ``BalancedExchange.levels),
   ("Theorem 3", ``BalancedExchange.representation),
   ("Lemma 4", ``BalancedExchange.four_of_rep),
   ("Lemma 5", ``BalancedExchange.flat_triangle),
   ("Lemma 6", ``BalancedExchange.metric_lift),
   ("Lemma 7", ``BalancedExchange.cost_difference),
   ("Lemma 8", ``BalancedExchange.swap_formula),
   ("Lemma 9", ``BalancedExchange.choose_pair),
   ("Lemma 10", ``BalancedExchange.cluster_drop),
   ("Lemma 11", ``BalancedExchange.residual_bound),
   ("Lemma 12", ``BalancedExchange.bicolor),
   ("Lemma 13", ``BalancedExchange.half_matching),
   ("Lemma 14", ``BalancedExchange.occupancy),
   ("Lemma 15", ``BalancedExchange.pair_bound),
   ("Theorem 16", ``BalancedExchange.gap),
   ("Corollary 17", ``BalancedExchange.stable),
   ("Corollary 18", ``BalancedExchange.quartet_bound),
   ("Theorem 19", ``BalancedExchange.sharp_gap),
   ("Lemma 20", ``BalancedExchange.joined_cut),
   ("Lemma 21", ``BalancedExchange.distinguished_difference),
   ("Lemma 22", ``BalancedExchange.equity),
   ("Lemma 23", ``BalancedExchange.surplus),
   ("Lemma 24", ``BalancedExchange.removal),
   ("Lemma 25", ``BalancedExchange.insertion),
   ("Lemma 26", ``BalancedExchange.bridge),
   ("Theorem 27", ``BalancedExchange.realize_uniform),
   ("Lemma 28", ``BalancedExchange.rate_exact),
   ("Lemma 29", ``BalancedExchange.prices),
   ("Theorem 30", ``BalancedExchange.trade_gap),
   ("Theorem 31", ``BalancedExchange.augmented_gap),
   ("Theorem 32", ``BalancedExchange.radius),
   ("Corollary 33", ``BalancedExchange.pair_radius),
   ("Lemma 34", ``BalancedExchange.forced),
   ("Lemma 35", ``BalancedExchange.layer_move),
   ("Lemma 36", ``BalancedExchange.distance_lower),
   ("Theorem 37", ``BalancedExchange.sharp_radius),
   ("Lemma 38", ``BalancedExchange.certificate_sound),
   ("Lemma 39", ``BalancedExchange.prices_iff),
   ("Lemma 40", ``BalancedExchange.reroute_cost),
   ("Theorem 41", ``BalancedExchange.alternative),
   ("Corollary 42", ``BalancedExchange.certificate_iff),
   ("Lemma 43", ``BalancedExchange.phase),
   ("Lemma 44", ``BalancedExchange.residual_difference),
   ("Theorem 45", ``BalancedExchange.global_certificate),
   ("Lemma 46", ``BalancedExchange.pool_cost),
   ("Lemma 47", ``BalancedExchange.pool_equity),
   ("Lemma 48", ``BalancedExchange.replace_blanks),
   ("Theorem 49", ``BalancedExchange.proximity),
   ("Lemma 50", ``BalancedExchange.realize_score),
   ("Lemma 51", ``BalancedExchange.force_best),
   ("Lemma 52", ``BalancedExchange.optimal_fill),
   ("Lemma 53", ``BalancedExchange.pair_cycle),
   ("Lemma 54", ``BalancedExchange.owner_condition),
   ("Lemma 55", ``BalancedExchange.cascade),
   ("Theorem 56", ``BalancedExchange.linked_pairs),
   ("Lemma 57", ``BalancedExchange.level_size),
   ("Lemma 58", ``BalancedExchange.row_exit),
   ("Theorem 59", ``BalancedExchange.forced_rows),
   ("Theorem 60", ``BalancedExchange.sharp_order)]

meta def solutionResults : List Name :=
  [``BalancedExchangeChallenge.four_of_rep,
   ``BalancedExchangeChallenge.flat_triangle,
   ``BalancedExchangeChallenge.lifted_four,
   ``BalancedExchangeChallenge.lifted_strong,
   ``BalancedExchangeChallenge.metric_lift,
   ``BalancedExchangeChallenge.representation,
   ``BalancedExchangeChallenge.lift_invariant,
   ``BalancedExchangeChallenge.sharp_gap,
   ``BalancedExchangeChallenge.gap,
   ``BalancedExchangeChallenge.stable,
   ``BalancedExchangeChallenge.quartet_bound,
   ``BalancedExchangeChallenge.joined_cut,
   ``BalancedExchangeChallenge.complete_spec,
   ``BalancedExchangeChallenge.distinguished_difference,
   ``BalancedExchangeChallenge.equity,
   ``BalancedExchangeChallenge.realize_uniform,
   ``BalancedExchangeChallenge.realize,
   ``BalancedExchangeChallenge.trade_gap,
   ``BalancedExchangeChallenge.augmented_gap,
   ``BalancedExchangeChallenge.radius,
   ``BalancedExchangeChallenge.pair_radius,
   ``BalancedExchangeChallenge.sharp_radius,
   ``BalancedExchangeChallenge.certificate_sound,
   ``BalancedExchangeChallenge.alternative,
   ``BalancedExchangeChallenge.certificate_iff,
   ``BalancedExchangeChallenge.phase,
   ``BalancedExchangeChallenge.residual_difference,
   ``BalancedExchangeChallenge.grouped_price,
   ``BalancedExchangeChallenge.global_certificate,
   ``BalancedExchangeChallenge.proximity,
   ``BalancedExchangeChallenge.sharp_order]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`BalancedExchange).isPrefixOf m && m != `BalancedExchange.Challenge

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
