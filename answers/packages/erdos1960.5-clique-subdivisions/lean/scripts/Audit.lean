module

public meta import Lean.Elab.Command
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
import all CliqueSubdivisions.Arrival
import all CliqueSubdivisions.ArrivalAgreement
import all CliqueSubdivisions.ArrivalCharge
import all CliqueSubdivisions.ArrivalClock
import all CliqueSubdivisions.ArrivalCompare
import all CliqueSubdivisions.ArrivalContact
import all CliqueSubdivisions.ArrivalJoint
import all CliqueSubdivisions.ArrivalLaw
import all CliqueSubdivisions.ArrivalLawBase
import all CliqueSubdivisions.ArrivalLawIncrement
import all CliqueSubdivisions.ArrivalLawInduction
import all CliqueSubdivisions.ArrivalLawMass
import all CliqueSubdivisions.ArrivalLawProjection
import all CliqueSubdivisions.ArrivalLawTight
import all CliqueSubdivisions.ArrivalLower
import all CliqueSubdivisions.ArrivalOrder
import all CliqueSubdivisions.ArrivalPaths
import all CliqueSubdivisions.ArrivalProfiles
import all CliqueSubdivisions.ArrivalRates
import all CliqueSubdivisions.ArrivalRecurrence
import all CliqueSubdivisions.ArrivalTV
import all CliqueSubdivisions.ArrivalTransfer
import all CliqueSubdivisions.ArrivalWindow
import all CliqueSubdivisions.AttachDefs
import all CliqueSubdivisions.AttachVertex
import all CliqueSubdivisions.BareAdjacent
import all CliqueSubdivisions.BareAdjacentLaw
import all CliqueSubdivisions.BareAdjacentPoisson
import all CliqueSubdivisions.BareBox
import all CliqueSubdivisions.BareClique
import all CliqueSubdivisions.BareCliqueRoute
import all CliqueSubdivisions.BareCliqueTails
import all CliqueSubdivisions.BareDeriv
import all CliqueSubdivisions.BareDistance
import all CliqueSubdivisions.BareDistanceGeometric
import all CliqueSubdivisions.BareDistanceRegular
import all CliqueSubdivisions.BareEmpty
import all CliqueSubdivisions.BareFull
import all CliqueSubdivisions.BareMaximum
import all CliqueSubdivisions.BareNormal
import all CliqueSubdivisions.BarePoissonSum
import all CliqueSubdivisions.BarePrefix
import all CliqueSubdivisions.BareProbability
import all CliqueSubdivisions.BareProfile
import all CliqueSubdivisions.BareReady
import all CliqueSubdivisions.BareReadyDefs
import all CliqueSubdivisions.BareReadyGraph
import all CliqueSubdivisions.BareReadyPoisson
import all CliqueSubdivisions.BareReadyScale
import all CliqueSubdivisions.BareRegular
import all CliqueSubdivisions.BareRegularDefs
import all CliqueSubdivisions.BareRegularFinite
import all CliqueSubdivisions.BareRegularMeans
import all CliqueSubdivisions.BareRouting
import all CliqueSubdivisions.BareShift
import all CliqueSubdivisions.BareSmall
import all CliqueSubdivisions.BareUniform
import all CliqueSubdivisions.Branch
import all CliqueSubdivisions.BranchAverage
import all CliqueSubdivisions.BranchBase
import all CliqueSubdivisions.BranchCost
import all CliqueSubdivisions.BranchGraph
import all CliqueSubdivisions.BranchPath
import all CliqueSubdivisions.BranchRank
import all CliqueSubdivisions.BranchShort
import all CliqueSubdivisions.BranchShuffle
import all CliqueSubdivisions.BranchWord
import all CliqueSubdivisions.Concentration
import all CliqueSubdivisions.Contact
import all CliqueSubdivisions.ContactBad
import all CliqueSubdivisions.ContactBlock
import all CliqueSubdivisions.ContactBucket
import all CliqueSubdivisions.ContactPaths
import all CliqueSubdivisions.ContactRatio
import all CliqueSubdivisions.ContactSwap
import all CliqueSubdivisions.Core
import all CliqueSubdivisions.CoreLaw
import all CliqueSubdivisions.Cyclic
import all CliqueSubdivisions.CyclicAccuracy
import all CliqueSubdivisions.CyclicAggregate
import all CliqueSubdivisions.CyclicBase
import all CliqueSubdivisions.CyclicCluster
import all CliqueSubdivisions.CyclicCode
import all CliqueSubdivisions.CyclicDefs
import all CliqueSubdivisions.CyclicLimit
import all CliqueSubdivisions.CyclicMass
import all CliqueSubdivisions.CyclicProduct
import all CliqueSubdivisions.CyclicResidual
import all CliqueSubdivisions.CyclicRoots
import all CliqueSubdivisions.Defs
import all CliqueSubdivisions.ExpClock
import all CliqueSubdivisions.ExpClockDefs
import all CliqueSubdivisions.ExpClockDensity
import all CliqueSubdivisions.ExpClockDistribution
import all CliqueSubdivisions.ExpClockEscape
import all CliqueSubdivisions.ExpClockGaps
import all CliqueSubdivisions.ExpClockPath
import all CliqueSubdivisions.ExpClockProduct
import all CliqueSubdivisions.ExpClockRenewal
import all CliqueSubdivisions.ExpClockSchedule
import all CliqueSubdivisions.ExpClockSplit
import all CliqueSubdivisions.ExpClockState
import all CliqueSubdivisions.ExpClockTies
import all CliqueSubdivisions.ExpClockTransition
import all CliqueSubdivisions.Family
import all CliqueSubdivisions.Far
import all CliqueSubdivisions.FarBase
import all CliqueSubdivisions.FarRoute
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
import all CliqueSubdivisions.ForestFull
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
import all CliqueSubdivisions.ForestUpper
import all CliqueSubdivisions.ForestUpperPoint
import all CliqueSubdivisions.ForestUpperSum
import all CliqueSubdivisions.Free
import all CliqueSubdivisions.FreeBorel
import all CliqueSubdivisions.FreeLow
import all CliqueSubdivisions.FreeRenewal
import all CliqueSubdivisions.FreeStrip
import all CliqueSubdivisions.GoodStep
import all CliqueSubdivisions.GrowingBracket
import all CliqueSubdivisions.GrowingBracketDefs
import all CliqueSubdivisions.GrowingCounts
import all CliqueSubdivisions.GrowingNormal
import all CliqueSubdivisions.GrowingObserve
import all CliqueSubdivisions.GrowingPivot
import all CliqueSubdivisions.GrowingPivotDefs
import all CliqueSubdivisions.GrowingPivotGraph
import all CliqueSubdivisions.GrowingPivotRating
import all CliqueSubdivisions.GrowingPivotRoots
import all CliqueSubdivisions.GrowingPowers
import all CliqueSubdivisions.GrowingRegular
import all CliqueSubdivisions.GrowingRegularFinite
import all CliqueSubdivisions.GrowingRegularLimit
import all CliqueSubdivisions.GrowingRegularPowers
import all CliqueSubdivisions.GrowingRegularTail
import all CliqueSubdivisions.GrowingScale
import all CliqueSubdivisions.GrowingScaleDefs
import all CliqueSubdivisions.GrowingScaleGrid
import all CliqueSubdivisions.GrowingScaleLocal
import all CliqueSubdivisions.GrowingScalePowers
import all CliqueSubdivisions.GrowingScaleSample
import all CliqueSubdivisions.GrowingScaleStep
import all CliqueSubdivisions.GrowingSteps
import all CliqueSubdivisions.GrowingWide
import all CliqueSubdivisions.Growth
import all CliqueSubdivisions.GrowthBase
import all CliqueSubdivisions.GrowthClock
import all CliqueSubdivisions.GrowthCounts
import all CliqueSubdivisions.GrowthHistogram
import all CliqueSubdivisions.GrowthPoisson
import all CliqueSubdivisions.GrowthScales
import all CliqueSubdivisions.GrowthTransfer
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
import all CliqueSubdivisions.Hit
import all CliqueSubdivisions.Insertion
import all CliqueSubdivisions.InsertionBase
import all CliqueSubdivisions.InsertionEstimate
import all CliqueSubdivisions.InsertionLimit
import all CliqueSubdivisions.InsertionLoss
import all CliqueSubdivisions.InsertionScale
import all CliqueSubdivisions.InsertionSeeds
import all CliqueSubdivisions.InsertionTrack
import all CliqueSubdivisions.InsertionWeight
import all CliqueSubdivisions.Inversion
import all CliqueSubdivisions.J1Base
import all CliqueSubdivisions.J1Exponential
import all CliqueSubdivisions.J1Grid
import all CliqueSubdivisions.J1Knots
import all CliqueSubdivisions.J1Linear
import all CliqueSubdivisions.J1Match
import all CliqueSubdivisions.J1Mesh
import all CliqueSubdivisions.J1MeshDefs
import all CliqueSubdivisions.J1Path
import all CliqueSubdivisions.J1Sync
import all CliqueSubdivisions.LengthArrival
import all CliqueSubdivisions.LengthCapture
import all CliqueSubdivisions.LengthEstimate
import all CliqueSubdivisions.LengthWindow
import all CliqueSubdivisions.Limit
import all CliqueSubdivisions.Marginal
import all CliqueSubdivisions.MarginalGraph
import all CliqueSubdivisions.MarginalPositive
import all CliqueSubdivisions.MarginalSupply
import all CliqueSubdivisions.Necessity
import all CliqueSubdivisions.Orthants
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
import all CliqueSubdivisions.PivotMoment
import all CliqueSubdivisions.PivotMomentChain
import all CliqueSubdivisions.PivotMomentEndpoint
import all CliqueSubdivisions.PivotMomentExplore
import all CliqueSubdivisions.PivotMomentGroup
import all CliqueSubdivisions.PivotRating
import all CliqueSubdivisions.PivotRetain
import all CliqueSubdivisions.PivotRoots
import all CliqueSubdivisions.PivotScales
import all CliqueSubdivisions.PivotStep
import all CliqueSubdivisions.PivotStepMoment
import all CliqueSubdivisions.PivotStepSqrt
import all CliqueSubdivisions.PivotStepTransfer
import all CliqueSubdivisions.PivotVolume
import all CliqueSubdivisions.PivotWindow
import all CliqueSubdivisions.Pivotal
import all CliqueSubdivisions.Poisson
import all CliqueSubdivisions.Process
import all CliqueSubdivisions.Profile
import all CliqueSubdivisions.Routing
import all CliqueSubdivisions.Sampling
import all CliqueSubdivisions.Separation
import all CliqueSubdivisions.SeparationBase
import all CliqueSubdivisions.SeparationMass
import all CliqueSubdivisions.SeparationWalk
import all CliqueSubdivisions.ShortAdvance
import all CliqueSubdivisions.ShortAdvanceCount
import all CliqueSubdivisions.ShortAdvanceLayer
import all CliqueSubdivisions.ShortAdvanceReady
import all CliqueSubdivisions.ShortAverage
import all CliqueSubdivisions.ShortBase
import all CliqueSubdivisions.ShortBudget
import all CliqueSubdivisions.ShortFront
import all CliqueSubdivisions.ShortFuel
import all CliqueSubdivisions.ShortLink
import all CliqueSubdivisions.ShortLinkAttempt
import all CliqueSubdivisions.ShortLinkBase
import all CliqueSubdivisions.ShortLinkPool
import all CliqueSubdivisions.ShortLinkSlope
import all CliqueSubdivisions.ShortPotential
import all CliqueSubdivisions.ShortPotentialBase
import all CliqueSubdivisions.ShortPotentialLoss
import all CliqueSubdivisions.ShortRouter
import all CliqueSubdivisions.ShortRouterChain
import all CliqueSubdivisions.ShortRouterLabels
import all CliqueSubdivisions.ShortRouterPassage
import all CliqueSubdivisions.ShortRun
import all CliqueSubdivisions.ShortScale
import all CliqueSubdivisions.ShortScaleBudget
import all CliqueSubdivisions.ShortScaleData
import all CliqueSubdivisions.ShortScaleDelay
import all CliqueSubdivisions.ShortScalePrice
import all CliqueSubdivisions.ShortScaleRounding
import all CliqueSubdivisions.ShortSchedule
import all CliqueSubdivisions.ShortSearch
import all CliqueSubdivisions.ShortStage
import all CliqueSubdivisions.ShortWord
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
import all CliqueSubdivisions.Slice
import all CliqueSubdivisions.Surplus
import all CliqueSubdivisions.TagBase
import all CliqueSubdivisions.TagChoice
import all CliqueSubdivisions.TagProduct
import all CliqueSubdivisions.TagSplit
import all CliqueSubdivisions.TagSymmetry
import all CliqueSubdivisions.Tagged
import all CliqueSubdivisions.Threshold
import all CliqueSubdivisions.Weights
import all CliqueSubdivisions.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `CliqueSubdivisionsChallenge.fixed_clique_limit,
    `CliqueSubdivisionsChallenge.independent_clique_limit,
    `CliqueSubdivisionsChallenge.necessary,
    `CliqueSubdivisionsChallenge.full_poisson,
    `CliqueSubdivisionsChallenge.full_histogram,
    `CliqueSubdivisionsChallenge.degree_comparison,
    `CliqueSubdivisionsChallenge.tcl_iff,
    `CliqueSubdivisionsChallenge.maximum_clique,
    `CliqueSubdivisionsChallenge.uniform_tcl,
    `CliqueSubdivisionsChallenge.tcl_normal,
    `CliqueSubdivisionsChallenge.adjacent,
    `CliqueSubdivisionsChallenge.gap_law,
    `CliqueSubdivisionsChallenge.gap_independent,
    `CliqueSubdivisionsChallenge.joint_tv,
    `CliqueSubdivisionsChallenge.joint_paths,
    `CliqueSubdivisionsChallenge.first_family_steps,
    `CliqueSubdivisionsChallenge.first_clique_step,
    `CliqueSubdivisionsChallenge.joint_gamma,
    `CliqueSubdivisionsChallenge.first_lengths,
    `CliqueSubdivisionsChallenge.growing_arrival_limit,
    `CliqueSubdivisionsChallenge.growing_normal]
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
