module

public meta import Lean.Elab.Command
import all CliqueSubdivisions.Core
import all CliqueSubdivisions.CoreLaw
import all CliqueSubdivisions.Defs
import all CliqueSubdivisions.Inversion
import all CliqueSubdivisions.Limit
import all CliqueSubdivisions.Necessity
import all CliqueSubdivisions.Pivotal
import all CliqueSubdivisions.Poisson
import all CliqueSubdivisions.Routing
import all CliqueSubdivisions.Surplus
import all CliqueSubdivisions.Weights
import all CliqueSubdivisions.Process
import all CliqueSubdivisions.Sampling
import all CliqueSubdivisions.Concentration
import all CliqueSubdivisions.Orthants
import all CliqueSubdivisions.Arrival
import all CliqueSubdivisions.GoodStep
import all CliqueSubdivisions.Hit
import all CliqueSubdivisions.Profile
import all CliqueSubdivisions.Threshold
import all CliqueSubdivisions.Family
import all CliqueSubdivisions.Slice
import all CliqueSubdivisions.Histogram
import all CliqueSubdivisions.HistogramAffinity
import all CliqueSubdivisions.HistogramConditional
import all CliqueSubdivisions.HistogramConvergence
import all CliqueSubdivisions.HistogramCount
import all CliqueSubdivisions.HistogramCutoff
import all CliqueSubdivisions.HistogramFit
import all CliqueSubdivisions.HistogramInfinite
import all CliqueSubdivisions.HistogramLaw
import all CliqueSubdivisions.HistogramMeans
import all CliqueSubdivisions.HistogramMode
import all CliqueSubdivisions.HistogramProduct
import all CliqueSubdivisions.HistogramRare
import all CliqueSubdivisions.HistogramRates
import all CliqueSubdivisions.HistogramTransfer
import all CliqueSubdivisions.Marginal
import all CliqueSubdivisions.MarginalGraph
import all CliqueSubdivisions.MarginalPositive
import all CliqueSubdivisions.MarginalSupply
import all CliqueSubdivisions.Simplicity
import all CliqueSubdivisions.SimplicityAssignment
import all CliqueSubdivisions.SimplicityCollisions
import all CliqueSubdivisions.SimplicityComparison
import all CliqueSubdivisions.SimplicityCore
import all CliqueSubdivisions.SimplicityCost
import all CliqueSubdivisions.SimplicityEdges
import all CliqueSubdivisions.SimplicityGraph
import all CliqueSubdivisions.SimplicityLists
import all CliqueSubdivisions.SimplicityMatching
import all CliqueSubdivisions.SimplicityProfile
import all CliqueSubdivisions.SimplicityWordLaw
import all CliqueSubdivisions.SimplicityWords
import all CliqueSubdivisions.Arms
import all CliqueSubdivisions.ArmsBudget
import all CliqueSubdivisions.ArmsChain
import all CliqueSubdivisions.ArmsColor
import all CliqueSubdivisions.ArmsCount
import all CliqueSubdivisions.ArmsFront
import all CliqueSubdivisions.ArmsGaps
import all CliqueSubdivisions.ArmsGraph
import all CliqueSubdivisions.ArmsInitial
import all CliqueSubdivisions.ArmsLaw
import all CliqueSubdivisions.ArmsLimits
import all CliqueSubdivisions.ArmsRoot
import all CliqueSubdivisions.ArmsRoutes
import all CliqueSubdivisions.ArmsRun
import all CliqueSubdivisions.ArmsSchedule
import all CliqueSubdivisions.ArmsSuppress
import all CliqueSubdivisions.Forest
import all CliqueSubdivisions.ForestAggregate
import all CliqueSubdivisions.ForestAtom
import all CliqueSubdivisions.ForestBorel
import all CliqueSubdivisions.ForestBoundary
import all CliqueSubdivisions.ForestBranching
import all CliqueSubdivisions.ForestClean
import all CliqueSubdivisions.ForestEGF
import all CliqueSubdivisions.ForestEnvelope
import all CliqueSubdivisions.ForestExterior
import all CliqueSubdivisions.ForestFit
import all CliqueSubdivisions.ForestLocal
import all CliqueSubdivisions.ForestMoment
import all CliqueSubdivisions.ForestNormalizer
import all CliqueSubdivisions.ForestParameter
import all CliqueSubdivisions.ForestPeel
import all CliqueSubdivisions.ForestRenewal
import all CliqueSubdivisions.ForestSaddle
import all CliqueSubdivisions.ForestScale
import all CliqueSubdivisions.ForestStirling
import all CliqueSubdivisions.ForestTailSum
import all CliqueSubdivisions.ForestTight
import all CliqueSubdivisions.ForestTilt
import all CliqueSubdivisions.Pivot
import all CliqueSubdivisions.PivotActive
import all CliqueSubdivisions.PivotBracket
import all CliqueSubdivisions.PivotCapture
import all CliqueSubdivisions.PivotDeletion
import all CliqueSubdivisions.PivotGraph
import all CliqueSubdivisions.PivotKernel
import all CliqueSubdivisions.PivotLabels
import all CliqueSubdivisions.PivotLaw
import all CliqueSubdivisions.PivotLower
import all CliqueSubdivisions.PivotRating
import all CliqueSubdivisions.PivotRetain
import all CliqueSubdivisions.PivotRoots
import all CliqueSubdivisions.PivotScales
import all CliqueSubdivisions.PivotStep
import all CliqueSubdivisions.PivotVolume
import all CliqueSubdivisions.PivotWindow
import all CliqueSubdivisions.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `CliqueSubdivisionsChallenge.core_histogram_limit,
    `CliqueSubdivisionsChallenge.supply_from_histogram,
    `CliqueSubdivisionsChallenge.positive_count_limit,
    `CliqueSubdivisionsChallenge.positive_clique_limit,
    `CliqueSubdivisionsChallenge.fixed_marginal,
    `CliqueSubdivisionsChallenge.independent_marginal,
    `CliqueSubdivisionsChallenge.simplicity_bound,
    `CliqueSubdivisionsChallenge.simplicity_of_tightness,
    `CliqueSubdivisionsChallenge.positive_simplicity,
    `CliqueSubdivisionsChallenge.fixed_threshold,
    `CliqueSubdivisionsChallenge.independent_threshold,
    `CliqueSubdivisionsChallenge.arm_bound,
    `CliqueSubdivisionsChallenge.positive_routing,
    `CliqueSubdivisionsChallenge.fixed_clique_threshold,
    `CliqueSubdivisionsChallenge.independent_clique_threshold,
    `CliqueSubdivisionsChallenge.core_concentration,
    `CliqueSubdivisionsChallenge.unconditional_profiles,
    `CliqueSubdivisionsChallenge.fixed_clique_limit,
    `CliqueSubdivisionsChallenge.independent_clique_limit,
    `CliqueSubdivisionsChallenge.first_family_steps,
    `CliqueSubdivisionsChallenge.first_clique_step,
    `CliqueSubdivisionsChallenge.core_replacement,
    `CliqueSubdivisionsChallenge.uniform_core,
    `CliqueSubdivisionsChallenge.necessary,
    `CliqueSubdivisionsChallenge.degree_test,
    `CliqueSubdivisionsChallenge.clique_test,
    `CliqueSubdivisionsChallenge.first_target,
    `CliqueSubdivisionsChallenge.first_clique,
    `CliqueSubdivisionsChallenge.weight_ratio,
    `CliqueSubdivisionsChallenge.weight_iteration,
    `CliqueSubdivisionsChallenge.restriction_bound,
    `CliqueSubdivisionsChallenge.weighted_moment,
    `CliqueSubdivisionsChallenge.moment_error,
    `CliqueSubdivisionsChallenge.restricted_tail,
    `CliqueSubdivisionsChallenge.clique_limit,
    `CliqueSubdivisionsChallenge.reverse_sum,
    `CliqueSubdivisionsChallenge.reverse_bound,
    `CliqueSubdivisionsChallenge.random_prefix,
    `CliqueSubdivisionsChallenge.clock_concentration,
    `CliqueSubdivisionsChallenge.joint_count_limit,
    `CliqueSubdivisionsChallenge.count_limit,
    `CliqueSubdivisionsChallenge.first_success,
    `CliqueSubdivisionsChallenge.joint_hit_limit,
    `CliqueSubdivisionsChallenge.clique_hit_limit,
    `CliqueSubdivisionsChallenge.fixed_edge_limit,
    `CliqueSubdivisionsChallenge.profile_control,
    `CliqueSubdivisionsChallenge.fixed_edge_endpoints,
    `CliqueSubdivisionsChallenge.independent_edge_limit,
    `CliqueSubdivisionsChallenge.independent_edge_endpoints,
    `CliqueSubdivisionsChallenge.family_window,
    `CliqueSubdivisionsChallenge.family_limit,
    `CliqueSubdivisionsChallenge.growing_limit,
    `CliqueSubdivisionsChallenge.slice_variance,
    `CliqueSubdivisionsChallenge.conditioned_histogram,
    `CliqueSubdivisionsChallenge.rare_histogram,
    `CliqueSubdivisionsChallenge.poisson_affinity,
    `CliqueSubdivisionsChallenge.rate_comparison,
    `CliqueSubdivisionsChallenge.histogram_profile,
    `CliqueSubdivisionsChallenge.histogram_limit,
    `CliqueSubdivisionsChallenge.full_poisson,
    `CliqueSubdivisionsChallenge.histogram_cutoff,
    `CliqueSubdivisionsChallenge.full_histogram,
    `CliqueSubdivisionsChallenge.histogram_mixture]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`CliqueSubdivisions).isPrefixOf mod then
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
