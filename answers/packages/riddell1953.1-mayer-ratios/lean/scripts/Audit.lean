module

public meta import Lean.Elab.Command
import all MayerRatios.Abel
import all MayerRatios.AbelIdentity
import all MayerRatios.Activity
import all MayerRatios.Anchor
import all MayerRatios.Angular
import all MayerRatios.AngularBound
import all MayerRatios.AngularSeries
import all MayerRatios.Averages
import all MayerRatios.Averaging
import all MayerRatios.Background
import all MayerRatios.BackgroundMass
import all MayerRatios.BackgroundSplit
import all MayerRatios.Balanced
import all MayerRatios.Bfs
import all MayerRatios.BfsDistance
import all MayerRatios.BfsEdges
import all MayerRatios.BfsPartition
import all MayerRatios.BfsProducts
import all MayerRatios.Block
import all MayerRatios.BlockAssemble
import all MayerRatios.BlockConnected
import all MayerRatios.BlockFactors
import all MayerRatios.BlockLabels
import all MayerRatios.BlockProducts
import all MayerRatios.Boundary
import all MayerRatios.Branch
import all MayerRatios.BranchAllocate
import all MayerRatios.BranchBelow
import all MayerRatios.BranchCodes
import all MayerRatios.BranchCount
import all MayerRatios.BranchCover
import all MayerRatios.BranchLaw
import all MayerRatios.BranchPrune
import all MayerRatios.BranchShift
import all MayerRatios.BranchWeight
import all MayerRatios.Break
import all MayerRatios.BreakCover
import all MayerRatios.BreakFactor
import all MayerRatios.BreakGlue
import all MayerRatios.BreakLevel
import all MayerRatios.BreakMass
import all MayerRatios.BreakPlan
import all MayerRatios.BreakSum
import all MayerRatios.Bulk
import all MayerRatios.Canon
import all MayerRatios.CanonComponent
import all MayerRatios.CanonGraph
import all MayerRatios.CanonIntegral
import all MayerRatios.Cayley
import all MayerRatios.CayleyLoss
import all MayerRatios.ChordTest
import all MayerRatios.Circle
import all MayerRatios.CircleDomain
import all MayerRatios.CircleIntegral
import all MayerRatios.CircleRadial
import all MayerRatios.CircleSingular
import all MayerRatios.CircleSingularScale
import all MayerRatios.Compare
import all MayerRatios.CompareSeries
import all MayerRatios.Confined
import all MayerRatios.Connected
import all MayerRatios.CountClosed
import all MayerRatios.CountDeviations
import all MayerRatios.CountLimit
import all MayerRatios.CountSphere
import all MayerRatios.CountTilt
import all MayerRatios.Curvature
import all MayerRatios.Cycle
import all MayerRatios.CycleGap
import all MayerRatios.CycleLower
import all MayerRatios.CycleMixed
import all MayerRatios.CycleUpper
import all MayerRatios.CycleUpperBound
import all MayerRatios.CycleUpperStep
import all MayerRatios.Decay
import all MayerRatios.DecayMass
import all MayerRatios.DecayWindow
import all MayerRatios.Defs
import all MayerRatios.DiffCentral
import all MayerRatios.DiffCentralBudget
import all MayerRatios.DiffCentralStep
import all MayerRatios.DiffDefs
import all MayerRatios.DiffOffsets
import all MayerRatios.DiffPool
import all MayerRatios.DiffSchedule
import all MayerRatios.DiffTails
import all MayerRatios.Differences
import all MayerRatios.Dimension
import all MayerRatios.Edge
import all MayerRatios.EnergyCriterion
import all MayerRatios.EnergyFall
import all MayerRatios.EnergyGap
import all MayerRatios.EnergyRadius
import all MayerRatios.EnergyRate
import all MayerRatios.EnergyStep
import all MayerRatios.Equal
import all MayerRatios.EqualKernel
import all MayerRatios.EqualityTriangle
import all MayerRatios.Finite
import all MayerRatios.FiniteBulk
import all MayerRatios.FiniteRates
import all MayerRatios.FiniteRay
import all MayerRatios.FlowBond
import all MayerRatios.FlowBound
import all MayerRatios.FlowExtreme
import all MayerRatios.FlowExtremeDiffuse
import all MayerRatios.FlowFinite
import all MayerRatios.FlowLimit
import all MayerRatios.FlowPath
import all MayerRatios.FlowPoint
import all MayerRatios.FlowSum
import all MayerRatios.GapBounds
import all MayerRatios.GapCertified
import all MayerRatios.GapContinuity
import all MayerRatios.GapDeriv
import all MayerRatios.GapHankel
import all MayerRatios.GapIntegral
import all MayerRatios.GapIntegralBox
import all MayerRatios.GapIntegralKernel
import all MayerRatios.GapIntegralLabels
import all MayerRatios.GapIntegralOrder
import all MayerRatios.GapSandwich
import all MayerRatios.GapStrict
import all MayerRatios.GapTable
import all MayerRatios.Ghost
import all MayerRatios.GhostBranch
import all MayerRatios.GhostBranchCount
import all MayerRatios.GhostBranches
import all MayerRatios.GhostDefs
import all MayerRatios.GhostDelete
import all MayerRatios.GhostDeleteSum
import all MayerRatios.GhostDeleteTree
import all MayerRatios.GhostDeleteWeight
import all MayerRatios.GhostPattern
import all MayerRatios.GhostPoisson
import all MayerRatios.GhostScaled
import all MayerRatios.GhostSector
import all MayerRatios.GhostSparse
import all MayerRatios.GhostSum
import all MayerRatios.GhostTranspose
import all MayerRatios.Graft
import all MayerRatios.GraftBalanced
import all MayerRatios.GraftCut
import all MayerRatios.GraftJoin
import all MayerRatios.GraftLabels
import all MayerRatios.GraftPairs
import all MayerRatios.GraftTree
import all MayerRatios.GraftWeight
import all MayerRatios.Growth
import all MayerRatios.Hard
import all MayerRatios.HardEqual
import all MayerRatios.HardFill
import all MayerRatios.HardSplit
import all MayerRatios.HotEntropy
import all MayerRatios.HotEntropyError
import all MayerRatios.HotLimit
import all MayerRatios.HotSlope
import all MayerRatios.Initial
import all MayerRatios.InitialPair
import all MayerRatios.InitialTriple
import all MayerRatios.Insertion
import all MayerRatios.Intensity
import all MayerRatios.Layers
import all MayerRatios.LeafSum
import all MayerRatios.Leaves
import all MayerRatios.Limit
import all MayerRatios.LogConvex
import all MayerRatios.Logarithm
import all MayerRatios.Marked
import all MayerRatios.Mass
import all MayerRatios.MatrixFailure
import all MayerRatios.Mixtures
import all MayerRatios.Modulus
import all MayerRatios.Moments
import all MayerRatios.Nbc
import all MayerRatios.NbcBernoulli
import all MayerRatios.NbcClique
import all MayerRatios.NbcEdges
import all MayerRatios.NbcRising
import all MayerRatios.NbcToggle
import all MayerRatios.NbcWeights
import all MayerRatios.Neighborhood
import all MayerRatios.Nonreal
import all MayerRatios.Optimum
import all MayerRatios.Overlap
import all MayerRatios.Phi
import all MayerRatios.PhiCompare
import all MayerRatios.PhiLimit
import all MayerRatios.PhiMax
import all MayerRatios.PhiRod
import all MayerRatios.PhiStrict
import all MayerRatios.Physical
import all MayerRatios.Pivot
import all MayerRatios.PivotBlock
import all MayerRatios.PivotDeriv
import all MayerRatios.PivotDerivSymmetry
import all MayerRatios.PivotDerivTerms
import all MayerRatios.Positive
import all MayerRatios.Profile
import all MayerRatios.Quant
import all MayerRatios.QuantGrowth
import all MayerRatios.QuantRatio
import all MayerRatios.QuantWindow
import all MayerRatios.Range
import all MayerRatios.Rare
import all MayerRatios.RareCount
import all MayerRatios.RareRate
import all MayerRatios.RareTilt
import all MayerRatios.Region
import all MayerRatios.RegionPairs
import all MayerRatios.Relabel
import all MayerRatios.RenewInterval
import all MayerRatios.Rigidity
import all MayerRatios.RodEquality
import all MayerRatios.RodGram
import all MayerRatios.RodGramIntegral
import all MayerRatios.RodGramKernel
import all MayerRatios.RodRate
import all MayerRatios.Rods
import all MayerRatios.RootSymmetry
import all MayerRatios.Screen
import all MayerRatios.ScreenCompare
import all MayerRatios.ScreenFar
import all MayerRatios.ScreenGrowth
import all MayerRatios.ScreenIntegral
import all MayerRatios.ScreenNear
import all MayerRatios.ScreenRate
import all MayerRatios.Secants
import all MayerRatios.SharpEdge
import all MayerRatios.Shift
import all MayerRatios.Shifted
import all MayerRatios.ShiftedFailure
import all MayerRatios.SiteVolume
import all MayerRatios.SlitArc
import all MayerRatios.SlitDefs
import all MayerRatios.SlitExpansion
import all MayerRatios.SlitIdentify
import all MayerRatios.SlitPath
import all MayerRatios.SlitReal
import all MayerRatios.SmoothFailure
import all MayerRatios.SmoothOrder
import all MayerRatios.SmoothShell
import all MayerRatios.SmoothShellBasic
import all MayerRatios.Soften
import all MayerRatios.SoftenCoefficient
import all MayerRatios.SoftenLimit
import all MayerRatios.SoftenWeight
import all MayerRatios.Spatial
import all MayerRatios.SpatialTail
import all MayerRatios.Sphere
import all MayerRatios.Strict
import all MayerRatios.StrictLoss
import all MayerRatios.StrictRod
import all MayerRatios.StrictSums
import all MayerRatios.Surface
import all MayerRatios.SurfacePair
import all MayerRatios.SurfaceTiling
import all MayerRatios.Suscept
import all MayerRatios.TestBlock
import all MayerRatios.TestIdentity
import all MayerRatios.TestKernel
import all MayerRatios.TestLabels
import all MayerRatios.TestRates
import all MayerRatios.Thermodynamics
import all MayerRatios.Tilings
import all MayerRatios.Tonks
import all MayerRatios.TranslateLoss
import all MayerRatios.Transport
import all MayerRatios.TransportBase
import all MayerRatios.TreeBase
import all MayerRatios.TreeEndpoint
import all MayerRatios.Trial
import all MayerRatios.TrialLattice
import all MayerRatios.TrialRegions
import all MayerRatios.Upward
import all MayerRatios.Value
import all MayerRatios.ValueCeiling
import all MayerRatios.ValueFloor
import all MayerRatios.ValueSeries
import all MayerRatios.Vary
import all MayerRatios.VaryBounds
import all MayerRatios.VaryPeak
import all MayerRatios.VarySlope
import all MayerRatios.Virial
import all MayerRatios.WallChoice
import all MayerRatios.WallCount
import all MayerRatios.WallGrid
import all MayerRatios.WallPressure
import all MayerRatios.WallThreshold
import all MayerRatios.Zeros
import all MayerRatios.ZerosError
import all MayerRatios.ZerosFactor
import all MayerRatios.ZerosGas
import all MayerRatios.ZerosLog
import all MayerRatios.ZerosPower
import all MayerRatios.ZerosScore
import all MayerRatios.Solution

open Lean Elab Command

/-- Audit the library and the comparator targets, including private helpers. -/
elab "#audit_package" : command => do
  let env ← getEnv
  let targets : List Name := [
    `MayerRatiosChallenge.bondFactor_mk,
    `MayerRatiosChallenge.penrosePartition,
    `MayerRatiosChallenge.penroseInterval,
    `MayerRatiosChallenge.penroseIdentity,
    `MayerRatiosChallenge.incrementsPreserve,
    `MayerRatiosChallenge.prioritiesInjective,
    `MayerRatiosChallenge.positionedIntegral,
    `MayerRatiosChallenge.connectedIntegrable,
    `MayerRatiosChallenge.connectedIntegral,
    `MayerRatiosChallenge.graphMayer_eq_mayer,
    `MayerRatiosChallenge.cayley,
    `MayerRatiosChallenge.increasingBound,
    `MayerRatiosChallenge.rodBound,
    `MayerRatiosChallenge.radiusInterval,
    `MayerRatiosChallenge.graphRatio,
    `MayerRatiosChallenge.increasingEq_of_lowerClique,
    `MayerRatiosChallenge.hardRods,
    `MayerRatiosChallenge.gateRenewal,
    `MayerRatiosChallenge.gateRates,
    `MayerRatiosChallenge.universalODE,
    `MayerRatiosChallenge.renewalIntervals,
    `MayerRatiosChallenge.uniformEdge,
    `MayerRatiosChallenge.edgeSum,
    `MayerRatiosChallenge.radialProfile,
    `MayerRatiosChallenge.pressureTail,
    `MayerRatiosChallenge.localMass,
    `MayerRatiosChallenge.densityDecay,
    `MayerRatiosChallenge.volumeRecursion,
    `MayerRatiosChallenge.volumeBound,
    `MayerRatiosChallenge.volumeLimit,
    `MayerRatiosChallenge.volumeExp,
    `MayerRatiosChallenge.bulkPressure,
    `MayerRatiosChallenge.logLoss,
    `MayerRatiosChallenge.strictGrowth,
    `MayerRatiosChallenge.soften,
    `MayerRatiosChallenge.growthRange,
    `MayerRatiosChallenge.strictRod,
    `MayerRatiosChallenge.triangleRigidity,
    `MayerRatiosChallenge.rodRecursion,
    `MayerRatiosChallenge.rodPressure,
    `MayerRatiosChallenge.rodEquality,
    `MayerRatiosChallenge.domainUnion,
    `MayerRatiosChallenge.thermodynamic,
    `MayerRatiosChallenge.pressureSeries,
    `MayerRatiosChallenge.sphereRepulsive,
    `MayerRatiosChallenge.bondVariation,
    `MayerRatiosChallenge.orderedBonds,
    `MayerRatiosChallenge.addedMass,
    `MayerRatiosChallenge.criticalPoint,
    `MayerRatiosChallenge.diffuseLimit,
    `MayerRatiosChallenge.infimumRadius,
    `MayerRatiosChallenge.radiusChange,
    `MayerRatiosChallenge.highPressure,
    `MayerRatiosChallenge.densityRate,
    `MayerRatiosChallenge.entropyRate,
    `MayerRatiosChallenge.pairBranch,
    `MayerRatiosChallenge.markedMass,
    `MayerRatiosChallenge.markedEdge,
    `MayerRatiosChallenge.dimensionODE,
    `MayerRatiosChallenge.dimensionEdge,
    `MayerRatiosChallenge.dimensionDecay,
    `MayerRatiosChallenge.pressureFloor,
    `MayerRatiosChallenge.pressureCeiling,
    `MayerRatiosChallenge.edgeRange,
    `MayerRatiosChallenge.holderRadius,
    `MayerRatiosChallenge.sharpHolder,
    `MayerRatiosChallenge.energyPos,
    `MayerRatiosChallenge.mixedTriangle,
    `MayerRatiosChallenge.energyGap,
    `MayerRatiosChallenge.unattained,
    `MayerRatiosChallenge.energyCriterion,
    `MayerRatiosChallenge.coefficientEquality,
    `MayerRatiosChallenge.splitExclusion,
    `MayerRatiosChallenge.fillExclusion,
    `MayerRatiosChallenge.hardInfimum,
    `MayerRatiosChallenge.sharpExclusions,
    `MayerRatiosChallenge.cycleGap,
    `MayerRatiosChallenge.cayleyLoss,
    `MayerRatiosChallenge.treeEndpoint,
    `MayerRatiosChallenge.cubeSurface,
    `MayerRatiosChallenge.cubeExcess,
    `MayerRatiosChallenge.countDeviations,
    `MayerRatiosChallenge.sphereDeviations,
    `MayerRatiosChallenge.siteVolume,
    `MayerRatiosChallenge.freeTrial,
    `MayerRatiosChallenge.sphereThreshold,
    `MayerRatiosChallenge.maximumProfile,
    `MayerRatiosChallenge.profileLimit,
    `MayerRatiosChallenge.strictProfile,
    `MayerRatiosChallenge.optimalProfile,
    `MayerRatiosChallenge.strictChange,
    `MayerRatiosChallenge.leafMixture,
    `MayerRatiosChallenge.angularContinuation,
    `MayerRatiosChallenge.pressureContinuation,
    `MayerRatiosChallenge.pressureSingularity,
    `MayerRatiosChallenge.differenceBounds,
    `MayerRatiosChallenge.shellPressure,
    `MayerRatiosChallenge.negativeSquare,
    `MayerRatiosChallenge.noSymmetricPowers,
    `MayerRatiosChallenge.strictHankel,
    `MayerRatiosChallenge.lateFailure,
    `MayerRatiosChallenge.smoothFailure,
    `MayerRatiosChallenge.nonrealObstruction,
    `MayerRatiosChallenge.shiftedFailure,
    `MayerRatiosChallenge.nonrealZeros,
    `MayerRatiosChallenge.smoothShifted,
    `MayerRatiosChallenge.binomialContinuation,
    `MayerRatiosChallenge.initialGrowth,
    `MayerRatiosChallenge.treeBounds,
    `MayerRatiosChallenge.curvature,
    `MayerRatiosChallenge.growthBounds,
    `MayerRatiosChallenge.universalRatio,
    `MayerRatiosChallenge.activityLaw,
    `MayerRatiosChallenge.mixture_window,
    `MayerRatiosChallenge.mayer_ratio,
    `MayerRatiosChallenge.scale_bound,
    `MayerRatiosChallenge.log_square_loss,
    `MayerRatiosChallenge.critical_mass,
    `MayerRatiosChallenge.susceptibility,
    `MayerRatiosChallenge.edge_bound,
    `MayerRatiosChallenge.encode_errors,
    `MayerRatiosChallenge.layer_peak,
    `MayerRatiosChallenge.block_cost,
    `MayerRatiosChallenge.pressure_limit,
    `MayerRatiosChallenge.secant_bound,
    `MayerRatiosChallenge.density_limit,
    `MayerRatiosChallenge.residual_bound,
    `MayerRatiosChallenge.weighted_to_mean,
    `MayerRatiosChallenge.interval_bound,
    `MayerRatiosChallenge.entropy_tangent,
    `MayerRatiosChallenge.deficit_tail,
    `MayerRatiosChallenge.negative_tail]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MayerRatios).isPrefixOf mod then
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
