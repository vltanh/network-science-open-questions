module

public import DisjointDensity.Scaling
public import DisjointDensity.Threshold
public import DisjointDensity.FixedDegree
public import DisjointDensity.Selection
public import DisjointDensity.Capped
public import DisjointDensity.Core
public import DisjointDensity.Cliques
public import DisjointDensity.Constants
public import DisjointDensity.Realization
public import DisjointDensity.Overlap
public import DisjointDensity.Certificate
public import DisjointDensity.ArcRounding

public section
open Finset
open DisjointDensity
open scoped Classical

namespace DisjointDensityChallenge

theorem regular (V : Type) [Fintype V] (H : Arc V) (h : Simple H) :
    Simple (build H) ∧ ∀ x, #(univ.filter (build H x)) = (Fintype.card V - 1) * width V := by
  exact DisjointDensity.regular V H h

theorem deficit (s t q e M B : ℕ) (hs : 0 < s) (ht : 0 < t)
    (hn : s + t ≤ 2*M) (he : e + q = s*t) (hb : 4*B < M)
    (hm : Meets M B ((e : ℝ) / Real.sqrt ((s : ℝ)*t))) :
    s + t = 2*M ∧ q ≤ 2*B ∧ M^2 ≤ s*t + 4*B := by
  exact DisjointDensity.deficit s t q e M B hs ht hn he hb hm

theorem blocks (V : Type) [Fintype V] (H : Arc V) (S T : Finset (Point V))
    (h : Disjoint S T) (hc : S ∪ T = univ)
    (hq : 2 * missing (build H) S T + 2 < width V) :
    ∃ X : Finset V, S = block X ∧ T = block Xᶜ := by
  exact DisjointDensity.blocks V H S T h hc hq

theorem cost (V : Type) [Fintype V] (H : Arc V) (X : Finset V) :
    missing (build H) (block X) (block Xᶜ) = 2 * edges H X Xᶜ := by
  exact DisjointDensity.cost V H X

theorem reduction (V : Type) [Fintype V] (H : Arc V) (a B : ℕ)
    (ha : 1 ≤ a) (hn : Fintype.card V = 2*a) (hb : B ≤ a^2) :
    Accepts (build H) (half V) B ↔ Bisects H B := by
  exact DisjointDensity.reduction V H a B ha hn hb

/-- Integer verification at a rational threshold. See `lem:squared`. -/
theorem squared (V : Type) (G : Arc V) (p q : ℕ) (hq : 0 < q) :
    AtLeast G p q ↔ ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
      (p:ℝ)/q ≤ density G S T := by
  exact DisjointDensity.squared V G p q hq

/-- The transformation from Simple Max Cut to a regular simple graph with integral test.
See `thm:maxCut`. -/
theorem maxCut (V : Type) [Fintype V] [Nonempty V] (F : Arc V) (hF : Simple F)
    (k : ℕ) (hk : k ≤ (Fintype.card V)^2) :
    let G := build (padCompl F)
    let M := half (V × Bool)
    let a := Fintype.card V
    Simple G ∧ Regular G ((2*a-1) * width (V × Bool)) ∧
      Fintype.card (Point (V × Bool)) = 2*M ∧ M = 4*a^2*(2*a+1) ∧ 0 < M ∧
      (AtLeast G (M^2 - 2*(a^2-k)) M ↔ ∃ X : Finset V, k ≤ edges F X Xᶜ) := by
  exact DisjointDensity.maxCut V F hF k hk

theorem sampleCounts (V C : Type) [Fintype V] [Fintype C] (H : Arc V)
    (h : ∀ u, ¬ H u u) (S T : Finset (V × C)) :
    (∑ f : V → C, #(sample S f)) * Fintype.card C = Fintype.card (V → C) * #S ∧
    (∑ f : V → C, edges H (sample S f) (sample T f)) * Fintype.card C ^ 2 =
      Fintype.card (V → C) * edges (blow C H) S T := by
  exact DisjointDensity.sampleCounts V C H h S T

theorem scaling (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H : Arc V) (h : ∀ u, ¬ H u u) (d : ℝ) (hd : 0 ≤ d) :
    Upper (blow C H) (Fintype.card C * d) ↔ Upper H d := by
  exact DisjointDensity.scaling V C H h d hd

/-- Majority in the dart cliques followed by balancing loses at most half a unit.
See `lem:cliqueLoss`. -/
theorem cliqueLoss (V : Type) [Fintype V] (H : Arc V) (hh : Simple H)
    (a k M : ℕ) (hn : Fintype.card V = 2*a) (hr : Regular H k)
    (hk : 3 ≤ k) (hm : M = a*k) (hm' : 12 ≤ M)
    (S T : Finset (Dart H)) (hs : S.Nonempty) (ht : T.Nonempty) (hd : Disjoint S T) :
    ∃ X : Finset V, #X = a ∧
      (edges H X Xᶜ : ℝ) ≤ (M:ℝ) * (M - density (cliqueComp H) S T) + 1/2 := by
  exact DisjointDensity.cliqueLoss V H hh a k M hn hr hk hm hm' S T hs ht hd

/-- The dense graph obtained by complementing matched dart cliques.
See `thm:cliqueThreshold`. -/
theorem cliqueThreshold (V : Type) [Fintype V] (H : Arc V) (hh : Simple H)
    (a k M B : ℕ) (hn : Fintype.card V = 2*a) (hr : Regular H k)
    (hk : 3 ≤ k) (hm : M = a*k) (hm' : 12 ≤ M) (hb : B ≤ M^2) :
    let G := cliqueComp H
    Fintype.card (Dart H) = 2*M ∧ Simple G ∧ Regular G (2*M-k-1) ∧
      (AtLeast G (M^2 - B) M ↔ Bisects H B) := by
  exact DisjointDensity.cliqueThreshold V H hh a k M B hn hr hk hm hm' hb

/-- For a connected graph of maximum degree three, the complement itself suffices.
See `thm:subcubic`. -/
theorem subcubic (V : Type) [Fintype V] (H : Arc V) (hh : Simple H)
    (hc : ∀ X : Finset V, X.Nonempty → Xᶜ.Nonempty → ∃ v ∈ X, ∃ w ∈ Xᶜ, H v w)
    (hd : ∀ v, #(univ.filter (H v)) ≤ 3)
    (M B : ℕ) (hn : Fintype.card V = 2*M) (hm : 12 ≤ M) (hb : B ≤ M^2) :
    let G : Arc V := fun x y => x ≠ y ∧ ¬ H x y
    AtLeast G (M^2 - B) M ↔ Bisects H B := by
  exact DisjointDensity.subcubic V H hh hc hd M B hn hm hb

/-- Bipartite regular graphs with the prescribed row and port structure.
See `lem:rowConstruction`. -/
theorem rowConstruction (V : Type) [Fintype V] [Nonempty V] (H : Arc V) (hh : Simple H)
    (w k : ℕ) (hk : 3 ≤ k) (hw : k ≤ w) (hv : Fintype.card V ≤ w) :
    ∃ J : Arc (Grid V (Fin w × Bool)), RowData H J ∧ Regular J k ∧
      Bipartite J ∧ (Connected H → Connected J) := by
  exact DisjointDensity.rowConstruction V H hh w k hk hw hv

/-- A high-scoring pair yields a bisection of cost at most the budget.
At equality the pair consists of whole blocks. See `lem:rowRound`. -/
theorem rowRound (V I : Type) [Fintype V] [Fintype I]
    (H : Arc V) (J : Arc (Grid V I)) (hJ : RowData H J)
    (a B m M : ℕ) (ha : 1 ≤ a) (hn : Fintype.card V = 2*a)
    (hw : Fintype.card I = m) (hm : 5*B < m) (hM : M = a*m^2)
    (S T : Finset (Grid V I)) (hs : S.Nonempty) (ht : T.Nonempty)
    (hd : Disjoint S T) (h : Meets M B (density (nonedges J) S T)) :
    ∃ X : Finset V, #X = a ∧ edges H X Xᶜ ≤ B ∧
      (edges H X Xᶜ = B → S = whole I X ∧ T = whole I Xᶜ) := by
  exact DisjointDensity.rowRound V I H J hJ a B m M ha hn hw hm hM S T hs ht hd h

/-- Fixed complement degree and a bipartite graph of missing edges.
See `thm:rowGap`. -/
theorem rowGap (V I : Type) [Fintype V] [Fintype I]
    (H : Arc V) (J : Arc (Grid V I)) (hJ : RowData H J)
    (a B m M : ℕ) (ha : 1 ≤ a) (hn : Fintype.card V = 2*a)
    (hw : Fintype.card I = m) (hm : 5*B < m) (hM : M = a*m^2)
    (k : ℕ) (hr : Regular J k) (hp : Bipartite J) :
    let G := nonedges J
    Fintype.card (Grid V I) = 2*M ∧ Simple G ∧ Regular G (2*M-k-1) ∧
      Bipartite (nonedges G) ∧ (AtLeast G (M^2 - 2*B) M ↔ Bisects H B) := by
  exact DisjointDensity.rowGap V I H J hJ a B m M ha hn hw hm hM k hr hp

/-- The Max Cut test with a connected bipartite regular complement.
See `thm:fixedDegree`. -/
theorem fixedDegree (V : Type) [Fintype V] [Nonempty V] (F : Arc V) (hh : Simple F)
    (k b : ℕ) (hk : 3 ≤ k) (hb : b ≤ (Fintype.card V)^2) :
    let a := Fintype.card V
    let w := 3*a^2 + k
    let M := a*(2*w)^2
    let W := Grid (V × Bool) (Fin w × Bool)
    ∃ G : Arc W, Fintype.card W = 2*M ∧ Simple G ∧ Regular G (2*M-k-1) ∧
      Bipartite (nonedges G) ∧ Connected (nonedges G) ∧ Regular (nonedges G) k ∧
      (AtLeast G (M^2 - 2*(a^2-b)) M ↔ ∃ X : Finset V, b ≤ edges F X Xᶜ) := by
  exact DisjointDensity.fixedDegree V F hh k b hk hb

/-- A loopless cut form attains its maximum on indicator vectors. See `lem:roundCut`. -/
theorem roundCut (V : Type) [Fintype V] (H : Kernel V) (hH : ∀ i, H i i = 0)
    (x : V → ℝ) (hx : Box x) :
    ∃ S : Finset V, form H x (fun i => 1 - x i) ≤ rectangle H S Sᶜ := by
  exact DisjointDensity.roundCut V H hH x hx

/-- Complete omitted vertices by unbiased independent choices. See `lem:completion`. -/
theorem completion (V : Type) [Fintype V] (H : Kernel V)
    (hH : Stochastic H) (hd : ∀ i, H i i = 0)
    (S T : Finset V) (hst : Disjoint S T) :
    ∃ X : Finset V, rectangle H S T + ((Fintype.card V : ℝ) - #S - #T) / 4 ≤
      rectangle H X Xᶜ := by
  exact DisjointDensity.completion V H hH hd S T hst

/-- The endpoint of the admissible interval for the matching weight. See `lem:coefficient`. -/
theorem coefficient (μ : ℝ) : Calibration μ ↔ coeff ≤ μ := by
  exact DisjointDensity.coefficient μ

/-- The scalar comparison for a pair of unequal or incomplete sides. See `lem:calibration`. -/
theorem calibration (s t e n μ : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hn : s + t ≤ n) (he : e ≤ s) (hμ : Calibration μ) :
    n * e + s * t + n * μ * s ≤
      (2 * e + (n - s - t) / 2 + n * (1 / 2 + μ)) * Real.sqrt (s * t) := by
  exact DisjointDensity.calibration s t e n μ hs hst hn he hμ

/-- A cut upper bound controls all disjoint rectangles. See `thm:transfer`. -/
theorem transfer (V : Type) [Fintype V] (H R : Kernel V) (γ μ : ℝ)
    (hH : Stochastic H) (hd : ∀ i, H i i = 0) (hR : Stochastic R)
    (hc : CutBound H γ) (hμ : Calibration μ) :
    UpperWeight (calibrated H R μ) (γ + 1 / 2 + μ) := by
  exact DisjointDensity.transfer V H R γ μ hH hd hR hc hμ

/-- A bisecting cut that crosses the entire auxiliary kernel attains the bound.
See `lem:attainment`. -/
theorem attainment (V : Type) [Fintype V] (H R : Kernel V) (γ μ : ℝ)
    (S : Finset V) (hS : 2 * #S = Fintype.card V)
    (hH : 2 * rectangle H S Sᶜ = γ * Fintype.card V) (hR : rectangle R S Sᶜ = #S) :
    rectangle (calibrated H R μ) S Sᶜ = (γ + 1 / 2 + μ) * scale S Sᶜ := by
  exact DisjointDensity.attainment V H R γ μ S hS hH hR

/-- Below the matching threshold a triangle profile beats the balanced score.
See `lem:triangle`. -/
theorem triangle (μ : ℝ) (hμ : μ < coeff) :
    ∃ t : ℝ, 1 < t ∧ t < 2 ∧
      (2/(1+t) + 1/2 + μ) * Real.sqrt t < 1 + t/(1+t) + μ := by
  exact DisjointDensity.triangle μ hμ

/-- A disjoint union of two sheets converts any maximum cut fraction into a balanced witness.
See `thm:dartProfile`. -/
theorem dartProfile (I U : Type) [Fintype I] [Fintype U]
    (v : I → U) (τ : Equiv.Perm I) (γ : ℝ)
    (hi : Function.Involutive τ) (hl : ∀ i, v i ≠ v (τ i)) (hγ : MaxFraction v τ γ) :
    Realizes (threeStep (sheets (project v)) (sheets (shuffle τ)))
      (shuffle (exchange I)) γ := by
  exact DisjointDensity.dartProfile I U v τ γ hi hl hγ

/-- A bilinear error bound perturbs every rectangular score by at most the same amount.
See `lem:robust`. -/
theorem robust (V : Type) [Fintype V] (A B : Kernel V) (δ : ℝ)
    (h : Near A B δ) (S T : Finset V) :
    |rectangle A S T - rectangle B S T| ≤ δ * scale S T := by
  exact DisjointDensity.robust V A B δ h S T

/-- Expander replacement changes the bilinear form by at most three mixing errors.
See `lem:replacement`. -/
theorem replacement (V : Type) [Fintype V] (A P B E R : Kernel V) (μ δ : ℝ)
    (hA : Stochastic A) (hP : Stochastic P) (hB : Stochastic B)
    (hδ : 0 ≤ δ) (h : Near A P δ) (he : Near E (uniform V) δ) :
    Near (sparse A B E R μ) (calibrated (threeStep P B) R μ) (3 * δ) := by
  exact DisjointDensity.replacement V A P B E R μ δ hA hP hB hδ h he

/-- The incidence graph of a shifted affine plane has small discrepancy. See `lem:incidence`. -/
theorem incidence (K : Type) [Field K] [Fintype K] (c : K) :
    (∀ p, ∑ q, adjacency (plane c) p q = Fintype.card K) ∧
    Near (adjacency (plane c)) (times (Fintype.card K) (uniform (Fiber K)))
      (Real.sqrt (Fintype.card K)) := by
  exact DisjointDensity.incidence K c

/-- Replacing parallel edges by disjoint incidence graphs preserves exact regularity.
See `lem:simplicity`. -/
theorem simplicity (V K : Type) [Fintype V] [Field K] [Fintype K]
    (L : V → V → Finset K) (D : ℕ) (h : regularLabels L D) :
    Simple (simpleLift L) ∧ Regular (simpleLift L) (D * Fintype.card K) := by
  exact DisjointDensity.simplicity V K L D h

/-- Uniform error for a simultaneous lift of all edge occurrences.
See `thm:fiberError`. -/
theorem fiberError (V K : Type) [Fintype V] [Field K] [Fintype K]
    (L : V → V → Finset K) (D : ℕ) (h : regularLabels L D) :
    Near (adjacency (simpleLift L))
      (times (Fintype.card K) (inflate (Fiber K) (multiple L)))
      (D * Real.sqrt (Fintype.card K)) := by
  exact DisjointDensity.fiberError V K L D h

/-- Uniform duplication preserves the operator error after degree normalization.
See `lem:inflation`. -/
theorem inflation (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H R : Kernel V) (δ : ℝ) (hδ : 0 ≤ δ) (h : Near H R δ) :
    Near (inflate C H) (inflate C R) δ := by
  exact DisjointDensity.inflation V C H R δ hδ h

/-- Fractional cuts of a uniformly duplicated loopless kernel can be rounded on the base.
See `lem:blockCut`. -/
theorem blockCut (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H : Kernel V) (hH : ∀ i, H i i = 0) (γ : ℝ) (h : CutBound H γ) :
    CutBound (inflate C H) γ := by
  exact DisjointDensity.blockCut V C H hH γ h

/-- A sparse simple regular graph inherits the calibrated score and spectral bound.
See `thm:transferGap`. -/
theorem transferGap (V K : Type) [Fintype V] [Field K] [Fintype K]
    (A P B E R : Kernel V) (L : V → V → Finset K)
    (D : ℕ) (d δ γ μ : ℝ)
    (hA : Stochastic A) (hP : Stochastic P) (hB : Stochastic B)
    (hc : Realizes (threeStep P B) R γ) (hμ : Calibration μ)
    (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hm : Near A P δ) (he : Near E (uniform V) δ)
    (hl : regularLabels L D) (hw : multiple L = times d (sparse A B E R μ)) :
    let G := simpleLift L
    let W := massScale K d
    let ε := liftError K D d δ
    Simple G ∧ Regular G (D * Fintype.card K) ∧
    Sandwich G (W * (γ + 1 / 2 + μ) - ε) (W * (γ + 1 / 2 + μ) + ε) ∧
    SpectralBound G (W * (1 + μ) + ε) := by
  exact DisjointDensity.transferGap V K A P B E R L D d δ γ μ hA hP hB hc hμ hd hδ hm he hl hw

/-- Sparse transference from darts and local and global expanders. See `thm:graphGap`. -/
theorem graphGap (I U K : Type) [Fintype I] [Fintype U] [Field K] [Fintype K]
    (v : I → U) (τ : Equiv.Perm I) (γ : ℝ)
    (hi : Function.Involutive τ) (hl : ∀ i, v i ≠ v (τ i)) (hγ : MaxFraction v τ γ)
    (A E : Kernel (Bool × I)) (h b : ℕ) (μ δ : ℝ)
    (hA : Stochastic A) (hE : Stochastic E)
    (hc : ∀ i j, v i.2 ≠ v j.2 → A i j = 0) (he : ∀ i, E i i = 0)
    (ha : ∀ i j, ∃ n : ℕ, (n:ℝ) = h * A i j)
    (hen : ∀ i j, ∃ n : ℕ, (n:ℝ) = (h:ℝ)^2 * E i j)
    (hb : (b:ℝ) = (h:ℝ)^2 * μ) (hμ : coeff ≤ μ)
    (hδ : 0 ≤ δ) (hm : Near A (sheets (project v)) δ)
    (hm' : Near E (uniform _) δ) (hq : 2*h^2 + b ≤ Fintype.card K) :
    let D := 2*h^2 + b
    let W := massScale K ((h:ℝ)^2)
    let ε := liftError K D ((h:ℝ)^2) δ
    ∃ G : Arc ((Bool × I) × Fiber K), Simple G ∧ Regular G (D * Fintype.card K) ∧
      Sandwich G (W * (γ + 1/2 + μ) - ε) (W * (γ + 1/2 + μ) + ε) ∧
      SpectralBound G (W * (1 + μ) + ε) := by
  exact DisjointDensity.graphGap I U K v τ γ hi hl hγ A E h b μ δ hA hE hc he ha hen hb hμ hδ hm hm' hq

/-- Optimal local cut values of the parity gadgets. See `lem:parity`. -/
theorem parity (r a b c : Bool) :
    parityCost r a b c = 14 + (if r then 2 else 0) +
      (if (a ^^ b ^^ c) = r then 2 else 0) := by
  exact DisjointDensity.parity r a b c

/-- The limiting ratios and the expansion bound. See `lem:ratios`. -/
theorem ratios :
    let offset := 1/2 + coeff
    (16/21 + offset)/(17/21 + offset) =
      (43 + 21*Real.sqrt 10)/(47 + 21*Real.sqrt 10) ∧
    (16/21 + offset)/(17/21 + offset) < 219/227 ∧
    (3/4 + offset)/((1+1/Real.sqrt 2)/2 + offset) < 463/500 ∧
    (1 + coeff)/(2 + coeff) < 51/100 := by
  exact DisjointDensity.ratios

/-- Spectral control of an arbitrary rectangle. See `lem:mixBound`. -/
theorem mixBound (V : Type) [Fintype V] [Nonempty V] (G : Arc V)
    (D : ℕ) (Λ : ℝ) (hg : Simple G) (hd : Regular G D) (hp : 0 ≤ Λ)
    (hl : SpectralBound G Λ) (S T : Finset V) :
    (edges G S T : ℝ) ≤ (Λ + D * scale S T / Fintype.card V) * scale S T := by
  exact DisjointDensity.mixBound V G D Λ hg hd hp hl S T

/-- Small rectangles are controlled by mixing, large ones by deleting common vertices.
See `thm:overlap`. -/
theorem overlap (V : Type) [Fintype V] [Nonempty V] (G : Arc V) (D : ℕ)
    (Λ u α β : ℝ) (hg : Simple G) (hd : Regular G D) (hp : 0 ≤ Λ)
    (hl : SpectralBound G Λ) (hu : 0 ≤ u) (hub : Upper G u)
    (ha : 0 < α) (hb : 0 ≤ β) (S T : Finset V)
    (hk : (#(S ∩ T) : ℝ) ≤ β * Fintype.card V) :
    (edges G S T : ℝ) ≤ max (Λ + D * α) (u + D * β / α) * scale S T := by
  exact DisjointDensity.overlap V G D Λ u α β hg hd hp hl hu hub ha hb S T hk

/-- Enlarging one side realizes any prescribed intersection up to half the order.
See `lem:enlarge`. -/
theorem enlarge (V : Type) [Fintype V] (G : Arc V) (S : Finset V)
    (hs : 2 * #S = Fintype.card V) (k : ℕ) (hk : 2 * k ≤ Fintype.card V) :
    ∃ T : Finset V, #(S ∩ T) = k ∧ edges G S Sᶜ ≤ edges G S T ∧
      2 * scale S T ≤ (Fintype.card V : ℝ) + k := by
  exact DisjointDensity.enlarge V G S hs k hk

/-- Putting the entire clique in both sets realizes the fixed-size score. See `lem:coreLift`. -/
theorem coreLift (V : Type) (F : Arc V) (C X : Finset V) (h : Disjoint X C) :
    let G : Arc V := fun i j =>
      (i ∈ C ∧ j ∈ C ∧ i ≠ j) ∨ (i ∉ C ∧ j ∉ C ∧ F i j)
    #(C ∪ X) = #C + #X ∧
      edges G (C ∪ X) (C ∪ X) = #C * (#C - 1) + edges F X X := by
  exact DisjointDensity.coreLift V F C X h

/-- A lower bound on overlap reduces to an induced subgraph of prescribed size.
See `thm:coreBound`. -/
theorem coreBound (V : Type) (F : Arc V) (C W : Finset V) (k : ℕ)
    (hw : ∀ i j, F i j → i ∈ W ∧ j ∈ W)
    (hc : 6 * #W + 1 ≤ #C) (hk : k ≤ #C) (S T : Finset V)
    (hst : #C + k ≤ #(S ∩ T)) :
    let G : Arc V := fun i j =>
      (i ∈ C ∧ j ∈ C ∧ i ≠ j) ∨ (i ∉ C ∧ j ∉ C ∧ F i j)
    ∃ X : Finset V, Disjoint X C ∧ #X = k ∧
      (edges G S T : ℝ) * (#C + k) ≤
        ((#C : ℝ) * (#C - 1 : ℕ) + edges F X X) * scale S T := by
  exact DisjointDensity.coreBound V F C W k hw hc hk S T hst

/-- Near the upper bound the omitted mass and the side imbalance are small.
See `lem:capDeficit`. -/
theorem capDeficit (P K s t e q δ D : ℝ)
    (hp : 4 ≤ P) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : e ≤ s*t) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (htot : s+t+δ = 2*P) (hm : e+q+K-δ ≤ s*t)
    (hscore : P^2 ≤ K+D+P*(e/Real.sqrt (s*t))) (hpos : 0 < s*t) :
    q ≤ D ∧ P*δ ≤ 4*D ∧ (P-s)^2 ≤ 4*D ∧ (P-t)^2 ≤ 4*D := by
  exact DisjointDensity.capDeficit P K s t e q δ D hp hs ht he hδ hq htot hm hscore hpos

/-- Rounding block profiles with a cap on the overlap. See `thm:portCut`. -/
theorem portCut (V : Type) [Fintype V] (H : Arc V) (a B : ℕ)
    (ha : 1 ≤ a) (hn : Fintype.card V = 2*a) (hB : B ≤ a^2)
    (r L K P s t e q δ : ℝ) (hr : 1 ≤ r) (hL : 100*(a:ℝ)^4*r ≤ L)
    (hK : 0 ≤ K) (hP : P = a*L+K) (hs : 0 < s) (ht : 0 < t)
    (he : e ≤ s*t) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (htot : s+t+δ = 2*P) (hm : e+q+K-δ ≤ s*t)
    (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ L)
    (hcov : ∀ i, L-δ ≤ x i+y i)
    (hsx : s ≤ K + ∑ i, x i) (hty : t ≤ K + ∑ i, y i)
    (hbl : ∑ i, min (x i) (y i) * (max (x i) (y i) - 1) ≤ q)
    (hport : ∑ p ∈ (univ.filter fun p : V × V => H p.1 p.2),
      max 0 (r+x p.1-L) * max 0 (r+y p.2-L) ≤ q)
    (hscore : P^2 ≤ K + (B+1/2 : ℝ)*r^2 + P*(e/Real.sqrt (s*t))) :
    Bisects H B := by
  exact DisjointDensity.portCut V H a B ha hn hB r L K P s t e q δ hr hL hK hP hs ht he hq hδ htot hm x y hx hy hcov hsx hty hbl hport hscore

/-- The hyperplane estimate for the contribution of one eligible arc. See `lem:angle`. -/
theorem angle (z b ρ : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hρ : ρ ≤ 1) (hmin : -(1 - z) ≤ ρ) (hjoint : b - 3/2 * (1-z) ≤ ρ) :
    z * (1/2 + b / Real.pi) ≤ hemisphere ρ := by
  exact DisjointDensity.angle z b ρ hz hz' hb hb' hρ hmin hjoint

/-- An individual normalized level in the semidefinite rounding rule. See `lem:oneLevel`. -/
theorem oneLevel (c R z r t ρ : ℝ) (hc : 0 < c) (hR : 1 ≤ R)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hr : 0 ≤ r) (hm : r ≤ min (R/c) c)
    (ht : 0 ≤ t) (ht' : c*t ≤ 1) (hρ : ρ ≤ 1)
    (hl : z*r/R - min (r/R) (t*(1-z/R)) - c*(1-z) ≤ (c+1/c)*ρ) :
    z * (1/2 + (r/R - min (r/R) (t*(1-1/R))) / (c+1/c) / Real.pi) ≤ hemisphere ρ := by
  exact DisjointDensity.oneLevel c R z r t ρ hc hR hz hz' hr hm ht ht' hρ hl

/-- Piecewise evaluation of the integrated lower bound for an arc. See `lem:curve`. -/
theorem curve (c R : ℝ) (hc : 0 < c) (hR : 1 ≤ R) :
    let m := min (R / c) c
    scoreCurve c R = m/2 + 7*m/(44*(c+1/c)*R) * max 0 (m - (R-1)/c) := by
  exact DisjointDensity.curve c R hc hR

/-- Midpoint quadrature for one arc, with its eligibility and conflict thresholds.
See `thm:arcScore`. -/
theorem arcScore (I : Type) [Fintype I] (c R z ν l : ℝ)
    (hc : 0 < c) (hR : 1 ≤ R) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hν : 0 ≤ ν) (hl : 0 ≤ l) (hl' : l ≤ min (R/c) c) (hcl : c*ν*l ≤ 1)
    (r w ρ : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (hm : ∀ i, r i ≤ min (R/c) c) (hρ : ∀ i, ρ i ≤ 1)
    (hcor : ∀ i, z*r i/R - min (r i/R) ((if r i ≤ l then ν*r i else 0) * (1-z/R)) -
      c*(1-z) ≤ (c+1/c)*ρ i)
    (hmass : ∑ i, w i = min (R/c) c)
    (hfirst : ∑ i, w i*r i = (min (R/c) c)^2/2)
    (hpart : ∑ i, w i * (if r i ≤ l then r i else 0) = l^2/2) :
    z * scoreCurve c R ≤ ∑ i, w i * hemisphere (ρ i) := by
  exact DisjointDensity.arcScore I c R z ν l hc hR hz hz' hν hl hl' hcl r w ρ hw hr hm hρ hcor hmass hfirst hpart

/-- Exact lower bound for the bias distribution. See `lem:certificate`. -/
theorem certificate (R : ℝ) (hR : 1 ≤ R) : 51001/100000 ≤ mixture R := by
  exact DisjointDensity.certificate R hR

/-- The potential guarantees the required disjoint density. See `lem:penalty`. -/
theorem penalty (s t c e x y f : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 < f - 51*e/200 * (c*x/s + y/(c*t))) :
    51/100 * (e / Real.sqrt (s*t)) * Real.sqrt (x*y) < f := by
  exact DisjointDensity.penalty s t c e x y f hs ht hc he hx hy hu

/-- A finite mixture of sufficiently profitable trials has a profitable deterministic realization.
See `lem:trial`. -/
theorem trial (I : Type) [Fintype I] (a gain cost value : I → ℝ)
    (e : ℝ) (he : 1 ≤ e) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hg : 51001/400000 * (e-1/1000000) ≤ ∑ i, a i*gain i)
    (hc : ∑ i, a i*cost i ≤ 1/2)
    (hv : ∀ i, gain i - 51*e/200 * cost i - 1/1000000 ≤ value i) :
    ∃ i, 0 < value i := by
  exact DisjointDensity.trial I a gain cost value e he ha hs hg hc hv

/-- Conditional choice with errors in averaging and in the evaluation of candidates.
See `lem:conditional`. -/
theorem conditional (I : Type) [Fintype I] (a exactValue estimate : I → ℝ)
    (v ε δ : ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hv : v - ε ≤ ∑ i, a i * exactValue i)
    (he : ∀ i, |exactValue i - estimate i| ≤ δ)
    (j : I) (hj : ∀ i, estimate i ≤ estimate j) :
    v - ε - 2*δ ≤ exactValue j := by
  exact DisjointDensity.conditional I a exactValue estimate v ε δ ha hs hv he j hj

end DisjointDensityChallenge
