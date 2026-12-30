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
import all MayerRatios.BarrierAngle
import all MayerRatios.BarrierChoose
import all MayerRatios.BarrierCut
import all MayerRatios.BarrierDefs
import all MayerRatios.BarrierDensity
import all MayerRatios.BarrierDom
import all MayerRatios.BarrierDomBound
import all MayerRatios.BarrierDomContour
import all MayerRatios.BarrierDomFourier
import all MayerRatios.BarrierDomRegular
import all MayerRatios.BarrierDomRoot
import all MayerRatios.BarrierFluid
import all MayerRatios.BarrierLap
import all MayerRatios.BarrierLapBox
import all MayerRatios.BarrierLapCoeff
import all MayerRatios.BarrierLapContinuous
import all MayerRatios.BarrierLapKernel
import all MayerRatios.BarrierLapLabels
import all MayerRatios.BarrierLapOrder
import all MayerRatios.BarrierLapSeries
import all MayerRatios.BarrierLoss
import all MayerRatios.BarrierNormal
import all MayerRatios.BarrierOver
import all MayerRatios.BarrierOverAngle
import all MayerRatios.BarrierOverInverse
import all MayerRatios.BarrierOverPhase
import all MayerRatios.BarrierOverScale
import all MayerRatios.BarrierPersistence
import all MayerRatios.BarrierPositive
import all MayerRatios.BarrierRate
import all MayerRatios.BarrierReflect
import all MayerRatios.BarrierRegular
import all MayerRatios.BarrierRemoval
import all MayerRatios.BarrierStrip
import all MayerRatios.BarrierThreshold
import all MayerRatios.BarrierTie
import all MayerRatios.BarrierTies
import all MayerRatios.BarrierTranslate
import all MayerRatios.BarrierVitali
import all MayerRatios.BarrierWeak
import all MayerRatios.BarrierWeakProfile
import all MayerRatios.BarrierWeakStrip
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
import all MayerRatios.CanonActivity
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
import all MayerRatios.CompactMoment
import all MayerRatios.CompactMomentGrowth
import all MayerRatios.CompactMomentLimit
import all MayerRatios.CompactMomentMeasure
import all MayerRatios.CompactMomentWeights
import all MayerRatios.Compare
import all MayerRatios.CompareSeries
import all MayerRatios.ConcaveBlock
import all MayerRatios.ConcaveDefs
import all MayerRatios.ConcaveDensity
import all MayerRatios.ConcaveGrid
import all MayerRatios.ConcaveLevel
import all MayerRatios.ConcaveMax
import all MayerRatios.ConcavePass
import all MayerRatios.ConcavePassCells
import all MayerRatios.ConcavePassSamples
import all MayerRatios.ConcavePassWave
import all MayerRatios.ConcaveSplit
import all MayerRatios.ConcaveSplitPerturb
import all MayerRatios.ConcaveSplitShape
import all MayerRatios.ConcaveSplitSupport
import all MayerRatios.ConcaveTie
import all MayerRatios.ConcaveZeros
import all MayerRatios.Confined
import all MayerRatios.Connected
import all MayerRatios.CountClosed
import all MayerRatios.CountDeviations
import all MayerRatios.CountLimit
import all MayerRatios.CountSphere
import all MayerRatios.CountTilt
import all MayerRatios.Curvature
import all MayerRatios.CutCompact
import all MayerRatios.CutCompactTilt
import all MayerRatios.CutComparison
import all MayerRatios.CutDefs
import all MayerRatios.CutImage
import all MayerRatios.CutInterior
import all MayerRatios.CutLead
import all MayerRatios.CutMax
import all MayerRatios.CutMove
import all MayerRatios.CutNear
import all MayerRatios.CutPhase
import all MayerRatios.CutTest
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
import all MayerRatios.Enclosure
import all MayerRatios.EnclosureClip
import all MayerRatios.EnclosureEntropy
import all MayerRatios.EnclosureExact
import all MayerRatios.EnclosureExactDelete
import all MayerRatios.EnclosureExactInterval
import all MayerRatios.EnclosureExactTail
import all MayerRatios.EnclosureRegion
import all MayerRatios.EnclosureWeights
import all MayerRatios.EnergyCriterion
import all MayerRatios.EnergyFall
import all MayerRatios.EnergyGap
import all MayerRatios.EnergyRadius
import all MayerRatios.EnergyRate
import all MayerRatios.EnergyStep
import all MayerRatios.Equal
import all MayerRatios.EqualKernel
import all MayerRatios.EqualityTriangle
import all MayerRatios.EveryShift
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
import all MayerRatios.FocalAccess
import all MayerRatios.FocalBranch
import all MayerRatios.FocalDefs
import all MayerRatios.FocalLocal
import all MayerRatios.FocalLocalDisk
import all MayerRatios.FocalLocalSquare
import all MayerRatios.FocalPersist
import all MayerRatios.FocalRoot
import all MayerRatios.FocalRoute
import all MayerRatios.FocalScale
import all MayerRatios.FocalScaleFacts
import all MayerRatios.FocalTop
import all MayerRatios.Front
import all MayerRatios.FrontAttach
import all MayerRatios.FrontAttachAverage
import all MayerRatios.FrontAttachEdges
import all MayerRatios.FrontAttachPermute
import all MayerRatios.FrontAttachSurvive
import all MayerRatios.FrontBasic
import all MayerRatios.FrontBound
import all MayerRatios.FrontCap
import all MayerRatios.FrontCapCluster
import all MayerRatios.FrontCapLog
import all MayerRatios.FrontCapShift
import all MayerRatios.FrontCapSum
import all MayerRatios.FrontCapVolume
import all MayerRatios.FrontCover
import all MayerRatios.FrontCoverMeasure
import all MayerRatios.FrontCoverPatch
import all MayerRatios.FrontDefs
import all MayerRatios.FrontDonate
import all MayerRatios.FrontDonateStep
import all MayerRatios.FrontDonateTaylor
import all MayerRatios.FrontDonateWeight
import all MayerRatios.FrontExterior
import all MayerRatios.FrontExteriorAnalytic
import all MayerRatios.FrontExteriorAverage
import all MayerRatios.FrontFull
import all MayerRatios.FrontFullAnalytic
import all MayerRatios.FrontFullBulk
import all MayerRatios.FrontFullGeometry
import all MayerRatios.FrontFullLimit
import all MayerRatios.FrontFullPatch
import all MayerRatios.FrontFullSchwarz
import all MayerRatios.FrontGrand
import all MayerRatios.FrontJensen
import all MayerRatios.FrontLog
import all MayerRatios.FrontLoss
import all MayerRatios.FrontMark
import all MayerRatios.FrontNeed
import all MayerRatios.FrontSpread
import all MayerRatios.FrontSpreadCube
import all MayerRatios.FrontSpreadKernel
import all MayerRatios.FrontSpreadWalk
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
import all MayerRatios.GlueRay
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
import all MayerRatios.HighBarrier
import all MayerRatios.HotEntropy
import all MayerRatios.HotEntropyError
import all MayerRatios.HotLimit
import all MayerRatios.HotSlope
import all MayerRatios.Initial
import all MayerRatios.InitialPair
import all MayerRatios.InitialTriple
import all MayerRatios.Insertion
import all MayerRatios.Intensity
import all MayerRatios.IslandDefs
import all MayerRatios.IslandImage
import all MayerRatios.IslandImageChart
import all MayerRatios.IslandImageSite
import all MayerRatios.IslandImageWindows
import all MayerRatios.IslandLimit
import all MayerRatios.IslandSeries
import all MayerRatios.IslandSum
import all MayerRatios.IslandTest
import all MayerRatios.Layers
import all MayerRatios.LeafSum
import all MayerRatios.Leaves
import all MayerRatios.Limit
import all MayerRatios.LogConvex
import all MayerRatios.Logarithm
import all MayerRatios.LowBarrier
import all MayerRatios.Marked
import all MayerRatios.Mass
import all MayerRatios.MatrixFailure
import all MayerRatios.Mixtures
import all MayerRatios.Modulus
import all MayerRatios.Moments
import all MayerRatios.MonotoneMoments
import all MayerRatios.MonotonePressure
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
import all MayerRatios.ProfileDefs
import all MayerRatios.ProfileDomain
import all MayerRatios.ProfileHolomorphic
import all MayerRatios.ProfileInsertion
import all MayerRatios.ProfileLimit
import all MayerRatios.ProfileLimitBranch
import all MayerRatios.ProfileLimitPropagate
import all MayerRatios.ProfileProduct
import all MayerRatios.ProfileProductComponent
import all MayerRatios.ProfileRoot
import all MayerRatios.ProfileRootLabels
import all MayerRatios.ProfileSites
import all MayerRatios.ProfileTransform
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
import all MayerRatios.RodsAtom
import all MayerRatios.RodsAtomDensity
import all MayerRatios.RodsAtomPin
import all MayerRatios.RodsAtomReplace
import all MayerRatios.RodsAtomSum
import all MayerRatios.RodsCollapse
import all MayerRatios.RodsConvexDefs
import all MayerRatios.RodsDefs
import all MayerRatios.RodsFacing
import all MayerRatios.RodsFailure
import all MayerRatios.RodsIsolate
import all MayerRatios.RodsLimit
import all MayerRatios.RodsLimitCells
import all MayerRatios.RodsLimitGeometry
import all MayerRatios.RodsLimitProducts
import all MayerRatios.RodsOrientation
import all MayerRatios.RodsPhase
import all MayerRatios.RodsPhaseArea
import all MayerRatios.RodsSeries
import all MayerRatios.RodsSlope
import all MayerRatios.RodsSlopeCells
import all MayerRatios.RodsSlopeLeft
import all MayerRatios.RodsStep
import all MayerRatios.RodsStepBounds
import all MayerRatios.RodsStepIntegral
import all MayerRatios.RodsStepMark
import all MayerRatios.RodsStepPairs
import all MayerRatios.RodsTransfer
import all MayerRatios.RodsWall
import all MayerRatios.RodsZeros
import all MayerRatios.RootSymmetry
import all MayerRatios.Screen
import all MayerRatios.ScreenCompare
import all MayerRatios.ScreenFar
import all MayerRatios.ScreenGrowth
import all MayerRatios.ScreenIntegral
import all MayerRatios.ScreenNear
import all MayerRatios.ScreenRate
import all MayerRatios.Secants
import all MayerRatios.Sector
import all MayerRatios.SectorCert
import all MayerRatios.SectorDefs
import all MayerRatios.SectorGeneric
import all MayerRatios.SectorOpen
import all MayerRatios.SectorOpenKernel
import all MayerRatios.SectorPass
import all MayerRatios.SectorPress
import all MayerRatios.SectorSupport
import all MayerRatios.SectorTie
import all MayerRatios.SectorTieAtom
import all MayerRatios.SectorTiePhase
import all MayerRatios.SectorTieRoots
import all MayerRatios.SectorTieStrip
import all MayerRatios.SectorWeak
import all MayerRatios.SectorWeakAtoms
import all MayerRatios.SectorWeakBound
import all MayerRatios.SectorWeakShift
import all MayerRatios.SectorWeakTransform
import all MayerRatios.SharpEdge
import all MayerRatios.Shift
import all MayerRatios.Shifted
import all MayerRatios.ShiftedFailure
import all MayerRatios.Shore
import all MayerRatios.ShoreAverage
import all MayerRatios.ShoreAverageCrossing
import all MayerRatios.ShoreAverageDensity
import all MayerRatios.ShoreBase
import all MayerRatios.ShoreCharge
import all MayerRatios.ShoreCut
import all MayerRatios.ShoreDefs
import all MayerRatios.ShoreExposure
import all MayerRatios.ShoreField
import all MayerRatios.ShoreFieldBase
import all MayerRatios.ShoreFieldCompare
import all MayerRatios.ShoreFieldInsert
import all MayerRatios.ShoreFieldMark
import all MayerRatios.ShoreFieldRange
import all MayerRatios.ShoreFieldSeries
import all MayerRatios.ShoreFolner
import all MayerRatios.ShoreFolnerCoeff
import all MayerRatios.ShoreFolnerDisk
import all MayerRatios.ShoreFolnerOverlap
import all MayerRatios.ShoreGuard
import all MayerRatios.ShoreMarked
import all MayerRatios.ShoreMean
import all MayerRatios.ShoreScene
import all MayerRatios.ShoreSceneArrival
import all MayerRatios.ShoreSceneDifferentiate
import all MayerRatios.ShoreSceneLaw
import all MayerRatios.ShoreScenePairs
import all MayerRatios.ShoreSceneScale
import all MayerRatios.ShoreSceneSeries
import all MayerRatios.ShoreSplit
import all MayerRatios.ShoreTrace
import all MayerRatios.ShoreTranslate
import all MayerRatios.ShoreTranslateEnergy
import all MayerRatios.SiteVolume
import all MayerRatios.SlitArc
import all MayerRatios.SlitAxis
import all MayerRatios.SlitDefs
import all MayerRatios.SlitExpansion
import all MayerRatios.SlitIdentify
import all MayerRatios.SlitPath
import all MayerRatios.SlitReal
import all MayerRatios.SmoothAverage
import all MayerRatios.SmoothDefs
import all MayerRatios.SmoothFailure
import all MayerRatios.SmoothGeneric
import all MayerRatios.SmoothLimit
import all MayerRatios.SmoothOrder
import all MayerRatios.SmoothPair
import all MayerRatios.SmoothPairContract
import all MayerRatios.SmoothPairDecay
import all MayerRatios.SmoothPairMixture
import all MayerRatios.SmoothPairScale
import all MayerRatios.SmoothPeaks
import all MayerRatios.SmoothSectors
import all MayerRatios.SmoothShell
import all MayerRatios.SmoothShellBasic
import all MayerRatios.SmoothSpace
import all MayerRatios.SmoothSpaceBump
import all MayerRatios.SmoothSpaceClosed
import all MayerRatios.SmoothTilt
import all MayerRatios.SoftArc
import all MayerRatios.SoftBounds
import all MayerRatios.SoftBoundsAnalytic
import all MayerRatios.SoftBoundsBase
import all MayerRatios.SoftBoundsGaps
import all MayerRatios.SoftBoundsMemory
import all MayerRatios.SoftBranch
import all MayerRatios.SoftControl
import all MayerRatios.SoftControlSeries
import all MayerRatios.SoftControlShell
import all MayerRatios.SoftCrossing
import all MayerRatios.SoftDefs
import all MayerRatios.SoftEnvelope
import all MayerRatios.SoftInverse
import all MayerRatios.SoftInverseDisk
import all MayerRatios.SoftInverseIterate
import all MayerRatios.SoftObstruction
import all MayerRatios.SoftPath
import all MayerRatios.SoftPressure
import all MayerRatios.SoftRenew
import all MayerRatios.SoftShift
import all MayerRatios.SoftSlope
import all MayerRatios.SoftSum
import all MayerRatios.SoftVolume
import all MayerRatios.SoftVolumeBox
import all MayerRatios.SoftVolumeKernel
import all MayerRatios.SoftVolumeLabels
import all MayerRatios.SoftVolumeLaplace
import all MayerRatios.SoftVolumeOrder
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
import all MayerRatios.SurfaceReal
import all MayerRatios.SurfaceTiling
import all MayerRatios.Suscept
import all MayerRatios.SwitchBranch
import all MayerRatios.SwitchCount
import all MayerRatios.SwitchCountLimit
import all MayerRatios.SwitchCountMap
import all MayerRatios.SwitchCrossing
import all MayerRatios.SwitchDefs
import all MayerRatios.SwitchDirection
import all MayerRatios.SwitchDirectionAxis
import all MayerRatios.SwitchDirectionFrequency
import all MayerRatios.SwitchFlow
import all MayerRatios.SwitchInitial
import all MayerRatios.SwitchInitialFrequency
import all MayerRatios.SwitchInitialSinc
import all MayerRatios.SwitchInverse
import all MayerRatios.SwitchNear
import all MayerRatios.SwitchOdds
import all MayerRatios.SwitchPersistent
import all MayerRatios.SwitchPhase
import all MayerRatios.SwitchTheorem
import all MayerRatios.SwitchTranslate
import all MayerRatios.SwitchTranslateScale
import all MayerRatios.TailTests
import all MayerRatios.TestBlock
import all MayerRatios.TestIdentity
import all MayerRatios.TestKernel
import all MayerRatios.TestLabels
import all MayerRatios.TestRates
import all MayerRatios.Thermodynamics
import all MayerRatios.ThresholdArc
import all MayerRatios.ThresholdArcAxis
import all MayerRatios.ThresholdArcBase
import all MayerRatios.ThresholdArcDeriv
import all MayerRatios.ThresholdArcEnds
import all MayerRatios.ThresholdArcInverse
import all MayerRatios.ThresholdArcTilt
import all MayerRatios.ThresholdArcValues
import all MayerRatios.ThresholdCut
import all MayerRatios.ThresholdDefs
import all MayerRatios.ThresholdExpansion
import all MayerRatios.ThresholdForm
import all MayerRatios.ThresholdGerm
import all MayerRatios.ThresholdLaw
import all MayerRatios.ThresholdLawAnalytic
import all MayerRatios.ThresholdLawGap
import all MayerRatios.ThresholdLog
import all MayerRatios.ThresholdLogDerivative
import all MayerRatios.ThresholdLogKernel
import all MayerRatios.ThresholdLogStrip
import all MayerRatios.ThresholdPrimitive
import all MayerRatios.ThresholdRadius
import all MayerRatios.ThresholdResidue
import all MayerRatios.ThresholdResidueChart
import all MayerRatios.ThresholdResidueLimit
import all MayerRatios.ThresholdResiduePole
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
import all MayerRatios.Tridiagonal
import all MayerRatios.TridiagonalBand
import all MayerRatios.TridiagonalMoments
import all MayerRatios.TridiagonalOrtho
import all MayerRatios.TridiagonalProjection
import all MayerRatios.UpperPressure
import all MayerRatios.UpperPressureIntegral
import all MayerRatios.UpperPressureRay
import all MayerRatios.UpperPressureTransform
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
    `MayerRatiosChallenge.graphRatio,
    `MayerRatiosChallenge.activityLaw,
    `MayerRatiosChallenge.graphMayer_eq_mayer,
    `MayerRatiosChallenge.thermodynamic,
    `MayerRatiosChallenge.pressureSeries,
    `MayerRatiosChallenge.growthBounds,
    `MayerRatiosChallenge.growthRange,
    `MayerRatiosChallenge.rodEquality,
    `MayerRatiosChallenge.coefficientEquality,
    `MayerRatiosChallenge.differenceBounds,
    `MayerRatiosChallenge.pressureContinuation,
    `MayerRatiosChallenge.pressureSingularity,
    `MayerRatiosChallenge.dimensionEdge,
    `MayerRatiosChallenge.uniformEdge,
    `MayerRatiosChallenge.edgeSum,
    `MayerRatiosChallenge.pressureCeiling,
    `MayerRatiosChallenge.edgeRange,
    `MayerRatiosChallenge.markedMass,
    `MayerRatiosChallenge.markedEdge,
    `MayerRatiosChallenge.volumeExp,
    `MayerRatiosChallenge.cycleGap,
    `MayerRatiosChallenge.cayleyLoss,
    `MayerRatiosChallenge.treeEndpoint,
    `MayerRatiosChallenge.fieldDomain,
    `MayerRatiosChallenge.folnerDomain,
    `MayerRatiosChallenge.freeBoundary,
    `MayerRatiosChallenge.boundaryCriterion,
    `MayerRatiosChallenge.guardPressure,
    `MayerRatiosChallenge.clippedPressure,
    `MayerRatiosChallenge.edgeApproach,
    `MayerRatiosChallenge.edgeMultiplicity,
    `MayerRatiosChallenge.edgeFull,
    `MayerRatiosChallenge.shellPressure,
    `MayerRatiosChallenge.negativeSquare,
    `MayerRatiosChallenge.noSymmetricPowers,
    `MayerRatiosChallenge.lateFailure,
    `MayerRatiosChallenge.smoothFailure,
    `MayerRatiosChallenge.nonrealObstruction,
    `MayerRatiosChallenge.everyShiftFails,
    `MayerRatiosChallenge.fixedShiftPasses,
    `MayerRatiosChallenge.nonrealZeros,
    `MayerRatiosChallenge.shiftedFailure,
    `MayerRatiosChallenge.smoothShifted,
    `MayerRatiosChallenge.softObstruction,
    `MayerRatiosChallenge.squareBranch,
    `MayerRatiosChallenge.smoothTails,
    `MayerRatiosChallenge.monotoneMoments,
    `MayerRatiosChallenge.monotoneHankel,
    `MayerRatiosChallenge.monotonePressure,
    `MayerRatiosChallenge.monotoneJacobi,
    `MayerRatiosChallenge.highBarrier,
    `MayerRatiosChallenge.lowBarrier,
    `MayerRatiosChallenge.cutTest,
    `MayerRatiosChallenge.barrierTransition,
    `MayerRatiosChallenge.sectorFree,
    `MayerRatiosChallenge.atomSector,
    `MayerRatiosChallenge.genericSectors,
    `MayerRatiosChallenge.smoothSectors,
    `MayerRatiosChallenge.realZeros,
    `MayerRatiosChallenge.intervals,
    `MayerRatiosChallenge.concaveZeros,
    `MayerRatiosChallenge.bondVariation,
    `MayerRatiosChallenge.criticalPoint,
    `MayerRatiosChallenge.diffuseLimit,
    `MayerRatiosChallenge.infimumRadius,
    `MayerRatiosChallenge.holderRadius,
    `MayerRatiosChallenge.maximumProfile,
    `MayerRatiosChallenge.profileLimit,
    `MayerRatiosChallenge.optimalProfile,
    `MayerRatiosChallenge.strictChange,
    `MayerRatiosChallenge.energyGap,
    `MayerRatiosChallenge.unattained,
    `MayerRatiosChallenge.energyCriterion,
    `MayerRatiosChallenge.sharpExclusions,
    `MayerRatiosChallenge.sphereRepulsive,
    `MayerRatiosChallenge.highPressure,
    `MayerRatiosChallenge.densityRate,
    `MayerRatiosChallenge.entropyRate,
    `MayerRatiosChallenge.exactCounts,
    `MayerRatiosChallenge.wallWeights,
    `MayerRatiosChallenge.enclosedCounts,
    `MayerRatiosChallenge.sphereThreshold]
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
