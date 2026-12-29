module

public meta import Lean.Elab.Command
import all SparseColours.AllTimes
import all SparseColours.Arcs
import all SparseColours.Article
import all SparseColours.ArticleDefs
import all SparseColours.Bipartite
import all SparseColours.Birthday
import all SparseColours.BlockDraws
import all SparseColours.BlockTail
import all SparseColours.BudgetRates
import all SparseColours.BudgetStability
import all SparseColours.Capping
import all SparseColours.Carry
import all SparseColours.CentralSpan
import all SparseColours.Centre
import all SparseColours.Chain
import all SparseColours.ChromaticDefs
import all SparseColours.ChromaticLimit
import all SparseColours.ChromaticOrder
import all SparseColours.ClassGrowth
import all SparseColours.Clock
import all SparseColours.ColourBans
import all SparseColours.Colours
import all SparseColours.CompactLaw
import all SparseColours.Continuation
import all SparseColours.CopyPairs
import all SparseColours.Correlation
import all SparseColours.CriticalDefs
import all SparseColours.Cross
import all SparseColours.CrossLaw
import all SparseColours.CrossMark
import all SparseColours.Crossing
import all SparseColours.Definitions
import all SparseColours.Degree
import all SparseColours.Deletion
import all SparseColours.Drift
import all SparseColours.Endpoints
import all SparseColours.Entropy
import all SparseColours.Erasure
import all SparseColours.Experiments
import all SparseColours.Exponential
import all SparseColours.Extension
import all SparseColours.Failure
import all SparseColours.FiniteSplit
import all SparseColours.Flux
import all SparseColours.Fresh
import all SparseColours.GaussianCost
import all SparseColours.Graph
import all SparseColours.Greedy
import all SparseColours.Hellinger
import all SparseColours.Herbst
import all SparseColours.Hitting
import all SparseColours.Identify
import all SparseColours.Interior
import all SparseColours.IntervalRisk
import all SparseColours.Isolated
import all SparseColours.LateCondition
import all SparseColours.LateEntropy
import all SparseColours.LateSimple
import all SparseColours.LeafErrors
import all SparseColours.LeafStep
import all SparseColours.Local
import all SparseColours.LocalLower
import all SparseColours.Locks
import all SparseColours.Loss
import all SparseColours.MarkedWindow
import all SparseColours.Mass
import all SparseColours.MeanGaps
import all SparseColours.Means
import all SparseColours.Motifs
import all SparseColours.NearCritical
import all SparseColours.NoRepeatTail
import all SparseColours.Occupation
import all SparseColours.OddCycle
import all SparseColours.OddLimit
import all SparseColours.Order
import all SparseColours.OrderSum
import all SparseColours.OverlapBound
import all SparseColours.Pairs
import all SparseColours.PaletteLimit
import all SparseColours.PartialOverlap
import all SparseColours.Partitions
import all SparseColours.Paths
import all SparseColours.PeelDefs
import all SparseColours.Peeling
import all SparseColours.PhiDelay
import all SparseColours.Planted
import all SparseColours.Polygon
import all SparseColours.PolygonMoment
import all SparseColours.Potential
import all SparseColours.Predict
import all SparseColours.Pushforward
import all SparseColours.Quadratic
import all SparseColours.QuantileBounds
import all SparseColours.Quantiles
import all SparseColours.Ranks
import all SparseColours.RateLimit
import all SparseColours.Reach
import all SparseColours.Relations
import all SparseColours.RelativeMass
import all SparseColours.Reserve
import all SparseColours.RestartDefs
import all SparseColours.ReverseWeight
import all SparseColours.RootPairs
import all SparseColours.Selection
import all SparseColours.Sensitivity
import all SparseColours.Setup
import all SparseColours.SharedEdges
import all SparseColours.SimpleTest
import all SparseColours.Slices
import all SparseColours.SplitRate
import all SparseColours.StagePair
import all SparseColours.StageSquare
import all SparseColours.StatisticDefs
import all SparseColours.Stopped
import all SparseColours.StoppedDefs
import all SparseColours.Summation
import all SparseColours.Tail
import all SparseColours.Tests
import all SparseColours.Tiling
import all SparseColours.TiltedTimes
import all SparseColours.TransferMean
import all SparseColours.Triangle
import all SparseColours.TwoTails
import all SparseColours.Uniform
import all SparseColours.Variation
import all SparseColours.Wedges
import all SparseColours.Window
import all SparseColours.WindowDefs
import all SparseColours.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `SparseColoursChallenge.star_deletion,
    `SparseColoursChallenge.graph_deletion,
    `SparseColoursChallenge.charged_bound,
    `SparseColoursChallenge.test_duration,
    `SparseColoursChallenge.hit_variance,
    `SparseColoursChallenge.identify_fails,
    `SparseColoursChallenge.class_after_incident,
    `SparseColoursChallenge.class_common,
    `SparseColoursChallenge.weighted_wedges,
    `SparseColoursChallenge.retain_cost,
    `SparseColoursChallenge.rank_sets,
    `SparseColoursChallenge.rank_mass,
    `SparseColoursChallenge.rank_first,
    `SparseColoursChallenge.rank_second,
    `SparseColoursChallenge.rank_cross,
    `SparseColoursChallenge.clock_moments,
    `SparseColoursChallenge.chain_moments,
    `SparseColoursChallenge.low_moment,
    `SparseColoursChallenge.block_moment,
    `SparseColoursChallenge.lift_motif,
    `SparseColoursChallenge.sign_bound,
    `SparseColoursChallenge.arc_density,
    `SparseColoursChallenge.extreme_tests,
    `SparseColoursChallenge.interior_test,
    `SparseColoursChallenge.quantile_gap,
    `SparseColoursChallenge.exponential_occupation,
    `SparseColoursChallenge.capped_variance,
    `SparseColoursChallenge.simple_occupation,
    `SparseColoursChallenge.simple_variance,
    `SparseColoursChallenge.simple_atom,
    `SparseColoursChallenge.sharp_window,
    `SparseColoursChallenge.linear_lower,
    `SparseColoursChallenge.uniform_occupation,
    `SparseColoursChallenge.restart_mean,
    `SparseColoursChallenge.increasing_occupation,
    `SparseColoursChallenge.late_independent,
    `SparseColoursChallenge.late_simple,
    `SparseColoursChallenge.stage_second,
    `SparseColoursChallenge.budget_stability,
    `SparseColoursChallenge.threshold_location,
    `SparseColoursChallenge.budget_curve,
    `SparseColoursChallenge.failure_sides,
    `SparseColoursChallenge.critical_probabilities,
    `SparseColoursChallenge.quadratic_onset,
    `SparseColoursChallenge.palette_separation,
    `SparseColoursChallenge.palette_bound,
    `SparseColoursChallenge.local_mass,
    `SparseColoursChallenge.two_tails,
    `SparseColoursChallenge.critical_extremes,
    `SparseColoursChallenge.critical_interior,
    `SparseColoursChallenge.floor_probability,
    `SparseColoursChallenge.odd_obstruction,
    `SparseColoursChallenge.typical,
    `SparseColoursChallenge.critical_choices,
    `SparseColoursChallenge.critical_mixture,
    `SparseColoursChallenge.floor_chromatic,
    `SparseColoursChallenge.sensitivity,
    `SparseColoursChallenge.hellinger,
    `SparseColoursChallenge.relative_mass,
    `SparseColoursChallenge.late_mass,
    `SparseColoursChallenge.uniform_location,
    `SparseColoursChallenge.stopped_weight,
    `SparseColoursChallenge.chromatic_law,
    `SparseColoursChallenge.crossing_window,
    `SparseColoursChallenge.defect_curve,
    `SparseColoursChallenge.occupation_estimates,
    `SparseColoursChallenge.leaf_comparison]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SparseColours).isPrefixOf mod then
      for decl in data.constNames do
        let deps ← liftCoreM <| collectAxioms decl
        unless deps.all allowed.contains do
          throwError m!"Unexpected axiom dependency in {decl} among {deps}"
        if targets.contains decl then
          logInfo m!"{decl} uses {deps}"
          seen := seen.insert decl
  for target in targets do
    unless seen.contains target do
      throwError m!"Missing target {target}"

#audit_package
