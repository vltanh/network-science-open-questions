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
import all SparseColours.BoundedExponential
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
import all SparseColours.Dense
import all SparseColours.DenseCounts
import all SparseColours.DenseInterleave
import all SparseColours.DenseScales
import all SparseColours.Deviation
import all SparseColours.DeviationDefs
import all SparseColours.DeviationFamily
import all SparseColours.DeviationLayers
import all SparseColours.DeviationLog
import all SparseColours.DeviationSets
import all SparseColours.DeviationUpper
import all SparseColours.DeviationWeight
import all SparseColours.Difference
import all SparseColours.DifferenceCoins
import all SparseColours.DifferenceDefs
import all SparseColours.DifferenceError
import all SparseColours.DifferenceLower
import all SparseColours.DifferenceStride
import all SparseColours.DifferenceUpper
import all SparseColours.Drift
import all SparseColours.EarlyBudget
import all SparseColours.EarlyCost
import all SparseColours.EarlyCriterion
import all SparseColours.EarlyDefs
import all SparseColours.EarlyPositive
import all SparseColours.Endpoints
import all SparseColours.Entropy
import all SparseColours.Erasure
import all SparseColours.Experiments
import all SparseColours.Exponential
import all SparseColours.Extension
import all SparseColours.Failure
import all SparseColours.FiniteSplit
import all SparseColours.FixedBlockDefs
import all SparseColours.FixedBlocks
import all SparseColours.FixedBudget
import all SparseColours.FixedClique
import all SparseColours.FixedCliqueDefs
import all SparseColours.FixedCoefficient
import all SparseColours.FixedCompare
import all SparseColours.FixedConditional
import all SparseColours.FixedCore
import all SparseColours.FixedCoreMarks
import all SparseColours.FixedCorePeel
import all SparseColours.FixedCorePositions
import all SparseColours.FixedCount
import all SparseColours.FixedCountLabels
import all SparseColours.FixedDefs
import all SparseColours.FixedKeys
import all SparseColours.FixedMinimum
import all SparseColours.FixedPartition
import all SparseColours.FixedPartitionEdges
import all SparseColours.FixedPartitionWitness
import all SparseColours.FixedPower
import all SparseColours.FixedPowerBounds
import all SparseColours.FixedResult
import all SparseColours.FixedScale
import all SparseColours.FixedTail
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
import all SparseColours.ManyLeaves
import all SparseColours.MarkedWindow
import all SparseColours.Mass
import all SparseColours.MeanGaps
import all SparseColours.Means
import all SparseColours.Motifs
import all SparseColours.NearCritical
import all SparseColours.NoRepeatTail
import all SparseColours.Obstruction
import all SparseColours.ObstructionCounts
import all SparseColours.ObstructionEmbedding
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
import all SparseColours.PathCoupling
import all SparseColours.Paths
import all SparseColours.PeelDefs
import all SparseColours.Peeling
import all SparseColours.PhiDelay
import all SparseColours.Planted
import all SparseColours.Polygon
import all SparseColours.PolygonMoment
import all SparseColours.Potential
import all SparseColours.Predict
import all SparseColours.Profile
import all SparseColours.ProfileCompact
import all SparseColours.ProfileConvergence
import all SparseColours.ProfileDefs
import all SparseColours.ProfileDistribution
import all SparseColours.ProfileEntire
import all SparseColours.ProfileEstimates
import all SparseColours.ProfileGrid
import all SparseColours.ProfileScale
import all SparseColours.Pushforward
import all SparseColours.Quadratic
import all SparseColours.QuantileBounds
import all SparseColours.Quantiles
import all SparseColours.Ranks
import all SparseColours.RateLimit
import all SparseColours.Reach
import all SparseColours.Relations
import all SparseColours.RelativeMass
import all SparseColours.RepeatCorrection
import all SparseColours.RepeatCorrectionTransfer
import all SparseColours.RepeatEdges
import all SparseColours.RepeatFinite
import all SparseColours.RepeatInterpolate
import all SparseColours.RepeatMass
import all SparseColours.RepeatMean
import all SparseColours.RepeatMeanBalance
import all SparseColours.RepeatMeanBudget
import all SparseColours.RepeatMeanMoment
import all SparseColours.RepeatMeanScale
import all SparseColours.RepeatMeanTails
import all SparseColours.RepeatStep
import all SparseColours.RepeatedLaw
import all SparseColours.RepeatedLawGlobal
import all SparseColours.Reserve
import all SparseColours.ReservedSlots
import all SparseColours.RestartDefs
import all SparseColours.ReverseWeight
import all SparseColours.RootPairs
import all SparseColours.SamplingDefs
import all SparseColours.Selection
import all SparseColours.Sensitivity
import all SparseColours.Setup
import all SparseColours.SharedEdges
import all SparseColours.ShiftDefs
import all SparseColours.SimpleTest
import all SparseColours.Slices
import all SparseColours.Slope
import all SparseColours.SlopeChord
import all SparseColours.SlopeChordDefs
import all SparseColours.SlopeCompare
import all SparseColours.SlopeDefs
import all SparseColours.SlopeEndpoint
import all SparseColours.SlopeFinite
import all SparseColours.SlopeInside
import all SparseColours.SlopeJoint
import all SparseColours.SlopeLimit
import all SparseColours.SlopeMix
import all SparseColours.SlopeShift
import all SparseColours.SlopeUpper
import all SparseColours.SlotCoins
import all SparseColours.SlotOrder
import all SparseColours.SplitRate
import all SparseColours.StagePair
import all SparseColours.StageSquare
import all SparseColours.StatisticDefs
import all SparseColours.Stopped
import all SparseColours.StoppedDefs
import all SparseColours.Summation
import all SparseColours.Surplus
import all SparseColours.SurplusBound
import all SparseColours.SurplusConnect
import all SparseColours.SurplusDefs
import all SparseColours.SurplusGraph
import all SparseColours.SurplusGreedy
import all SparseColours.SurplusSplit
import all SparseColours.Tail
import all SparseColours.Tests
import all SparseColours.Tetra
import all SparseColours.TetraChance
import all SparseColours.TetraPlant
import all SparseColours.TetraWords
import all SparseColours.Tiling
import all SparseColours.TiltedTimes
import all SparseColours.TransferMean
import all SparseColours.Triangle
import all SparseColours.TwoTails
import all SparseColours.Uniform
import all SparseColours.Variation
import all SparseColours.Vector
import all SparseColours.VectorClique
import all SparseColours.VectorCore
import all SparseColours.VectorData
import all SparseColours.VectorDefs
import all SparseColours.VectorEarly
import all SparseColours.VectorObstruction
import all SparseColours.VectorPlant
import all SparseColours.VectorSharpDefs
import all SparseColours.VectorTransfer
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
    `SparseColoursChallenge.main_answer,
    `SparseColoursChallenge.location_law,
    `SparseColoursChallenge.local_law,
    `SparseColoursChallenge.critical_tests,
    `SparseColoursChallenge.chromatic_law,
    `SparseColoursChallenge.crossing_window,
    `SparseColoursChallenge.defect_curve,
    `SparseColoursChallenge.occupation_estimates,
    `SparseColoursChallenge.leaf_comparison,
    `SparseColoursChallenge.binomial_shift,
    `SparseColoursChallenge.sharp_differences,
    `SparseColoursChallenge.budget_slope,
    `SparseColoursChallenge.chord_limit,
    `SparseColoursChallenge.joint_shift,
    `SparseColoursChallenge.shift_obstruction,
    `SparseColoursChallenge.early_law,
    `SparseColoursChallenge.profile_law,
    `SparseColoursChallenge.surplus_witness,
    `SparseColoursChallenge.sparse_deviation,
    `SparseColoursChallenge.repeat_count,
    `SparseColoursChallenge.repeat_step,
    `SparseColoursChallenge.sampling_law,
    `SparseColoursChallenge.sampling_mean,
    `SparseColoursChallenge.repeat_correction,
    `SparseColoursChallenge.repeat_correction_lower,
    `SparseColoursChallenge.fixed_budget,
    `SparseColoursChallenge.fixed_core,
    `SparseColoursChallenge.clique_coefficient]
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
