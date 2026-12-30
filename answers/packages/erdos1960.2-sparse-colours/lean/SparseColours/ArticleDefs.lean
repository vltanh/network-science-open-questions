module

public import SparseColours.StoppedDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

open Filter Topology

/-- Chromatic number at a limiting edge density in the uniform simple model. -/
structure ChromaticLaw : Prop where
  first_gap : 1/2 < threshold 3 0
  palette_separation :
    (∀ (q : ℕ) [NeZero q], 3 ≤ q → threshold q 0 < threshold (q+1) 0) ∧
    Tendsto (fun q : ℕ => threshold (q+1) 0) atTop atTop
  convergence (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    Tendsto (fun n : ℕ => meanAt q n 0 / n) atTop (𝓝 (threshold q 0))
  typical (q : ℕ) [NeZero q] (hq : 3 ≤ q) {m : ℕ → ℕ} {c : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hl : lowerBoundary q < c) (hu : c < threshold q 0) :
    Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 1)
  critical_choices (q : ℕ) [NeZero q] (hq : 3 ≤ q) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0))) :
    Tendsto (fun n => chromaticProb n (m n) q + chromaticProb n (m n) (q+1)) atTop (𝓝 1) ∧
    (Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n 0) / Real.sqrt n) atTop atBot) ∧
    (Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n 0) / Real.sqrt n) atTop atTop) ∧
    ∀ u : ℝ, 0 < u → u < 1 →
      (Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u) ↔
        Tendsto (fun n => ((m n:ℝ) - crossingQuantile (Fin n) q 0 u) /
          Real.sqrt n) atTop (𝓝 0))
  critical_mixture (q : ℕ) [NeZero q] (hq : 3 ≤ q) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) ∧
      Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0)) ∧
      Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 (1-u)) ∧
      Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u)
  floor_chromatic (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ chromaticProb n ⌊threshold q 0 * n⌋₊ (q+1)

/-- Width and variance bounds in the coupled simple graph process. -/
structure WidthLaw : Prop where
  simple_variance (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
        total (feasible q r) 0 ω.val) ≤ C * (Fintype.card V : ℝ)
  linear_lower (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * (Fintype.card V : ℝ) ≤
        variance (fun ω : Fresh V ((Fintype.card V).choose 2) =>
          total (feasible q r) 0 ω.val)
  sharp_window (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧ ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ r : ℕ, r ≤ R * Fintype.card V →
      c * Real.sqrt (Fintype.card V) ≤
          (crossingQuantile V q r b : ℝ) - crossingQuantile V q r a ∧
      (crossingQuantile V q r b : ℝ) - crossingQuantile V q r a ≤
          C * Real.sqrt (Fintype.card V)

/-- The width question and the mean lifetime of the independent continuation. -/
structure MainAnswer : Prop extends WidthLaw where
  restart_mean (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2*q ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      Tendsto (fun m => draws (feasible q r) m (0 : Multiset (Pair V))) atTop (𝓝 0) ∧
      ∃ s : ℝ, s ≤ C ∧ IsLUB (Set.range (fun p : ℕ × ℕ =>
        restartPart V q r p.1 p.2)) s ∧
      Tendsto (fun m => restartPart V q r m m) atTop (𝓝 s)

/-- Adjacent jump bounds and tails in the centred window. -/
structure LocalLaw : Prop where
  local_mass (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, |(m:ℝ) - meanAt q n r| ≤ δ*n →
      let p := failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m
      c * Real.exp (-C * ((m:ℝ) - meanAt q n r)^2 / n) / Real.sqrt n ≤ p ∧
        p ≤ C / Real.sqrt n
  two_tails (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, |(m:ℝ) - meanAt q n r| ≤ δ*n →
      let p := failureProb (Fin n) q r m
      let u := ((m:ℝ) - meanAt q n r)^2 / n
      c * Real.exp (-C * u) ≤ min p (1-p) ∧
        (meanAt q n r ≤ m → 1-p ≤ C * Real.exp (-c * u))
  late_mass (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      ∀ m : ℕ, meanAt q n r ≤ m → (m:ℝ) - meanAt q n r ≤ δ*n →
      let p := failureProb (Fin n) q r (m+1) - failureProb (Fin n) q r m
      let z := ((m:ℝ) - meanAt q n r)^2/n
      c * Real.exp (-C*z) ≤ Real.sqrt n * p ∧ Real.sqrt n * p ≤ C * Real.exp (-c*z)

/-- Width, variance and local estimates at bounded defect density. -/
structure CrossingWindow : Prop extends WidthLaw, LocalLaw

/-- Limiting density, finite mean comparison and the onset of positive cost. -/
structure LocationLaw : Prop where
  threshold_location (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s : ℝ} (hs : 0 ≤ s) :
    1/2 < threshold q s ∧
    (∀ r : ℕ → ℕ, Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s) →
      Tendsto (fun n => meanAt q n (r n) / n) atTop (𝓝 (threshold q s))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      meanAt q n ⌊s*n⌋₊ ≤ threshold q s * n + C * Real.sqrt n + 1
  budget_curve (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ R →
      y-x ≤ threshold q y - threshold q x ∧
      threshold q y - threshold q x ≤ C * (Real.sqrt y - Real.sqrt x)
  uniform_location (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ R → ∀ n : ℕ,
      meanAt q n ⌊s*n⌋₊ ≤ threshold q s * n + C * Real.sqrt n + 1
  failure_sides (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s c : ℝ} (hs : 0 ≤ s)
    {m r : ℕ → ℕ} (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 c))
    (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    (c < threshold q s →
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 0)) ∧
    (threshold q s < c →
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 1))
  quadratic_onset (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧
      ∀ n m r : ℕ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (threshold q 0 + δ) * n ≤ m → (r:ℝ) ≤ b*δ^2*n →
      1 - failureProb (Fin n) q r m ≤ C * Real.exp (-c*δ^2*n)

/-- Limiting probabilities at critical density and tests on edge counts. -/
structure CriticalTests : Prop where
  critical_probabilities (q : ℕ) [NeZero q] (hq : 3 ≤ q) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {r : ℕ → ℕ} (hr : Tendsto (fun n => (r n:ℝ) / n) atTop (𝓝 s)) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) ∧
      Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q s)) ∧
      Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 u)
  critical_extremes (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {m r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) :
    (Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 0) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n (r n)) / Real.sqrt n) atTop atBot) ∧
    (Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n (r n)) / Real.sqrt n) atTop atTop)
  critical_interior (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {m r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 u) ↔
      Tendsto (fun n => ((m n:ℝ) - crossingQuantile (Fin n) q (r n) u) /
        Real.sqrt n) atTop (𝓝 0)
  floor_probability (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ R →
      c ≤ failureProb (Fin n) q ⌊s*n⌋₊ ⌊threshold q s*n⌋₊

/-- Threshold curve and critical probability tests. -/
structure DefectCurve : Prop extends LocationLaw, CriticalTests

/-- Active fraction integrated over the level of the last successful prefix. -/
structure OccupationEstimates : Prop where
  stopped_weight (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      ∀ W : Multiset (Pair V) → ℝ, Monotone W → 0 ≤ W 0 →
      avg (fun ω : Fin L → Pair V => total (fun x => activity q r x * W x) 0 ω) ≤
        K * avg (fun ω : Fin L → Pair V => W (lastSuccess q r 0 ω))
  exponential_occupation (Γ : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      avg (fun ω : Fin L → Pair V => Real.exp (t * total (activity q r) 0 ω)) ≤ 2
  capped_variance (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      variance (fun ω : Fin L → Pair V => total (feasible q r) 0 ω) ≤ C * L
  late_independent (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      let H : (Fin L → Pair V) → ℝ := total (feasible q r) 0
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        avg (fun ω => Real.exp (t * (H ω - avg H))) ≤ Real.exp (C * L * t^2)
  uniform_occupation (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ t B : ℝ, 0 < t ∧ 0 < B ∧ ∀ {V : Type} [Fintype V], 2*q ≤ Fintype.card V →
      ∀ r : ℕ, r ≤ R * Fintype.card V →
      (∀ L : ℕ, avg (fun ω : Fin L → Pair V =>
        Real.exp (t * total (activity q r) 0 ω)) ≤ B) ∧
      (∀ L : ℕ, L ≤ (Fintype.card V).choose 2 → avg (fun ω : Fresh V L =>
        Real.exp (t * total (activity q r) 0 ω.val)) ≤ B)

/-- Effect of one insertion on the laws of statistics invariant under leaf insertion. -/
structure LeafComparison : Prop where
  sensitivity (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ F : Multiset (Pair (Fin n)) → ℝ, ignoresLeaves F →
      let X := fun ω : Fresh (Fin n) m => F (edgeBag ω)
      let Y := fun ω : Fresh (Fin n) (m+1) => F (edgeBag ω)
      n * (avg X - avg Y)^2 ≤ C * (variance X + variance Y)
  hellinger (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m < Γ*n →
      ∀ {A : Type} [Fintype A] (F : Multiset (Pair (Fin n)) → A), ignoresLeaves F →
      n * ∑ a : A, (Real.sqrt (statLaw m F a) - Real.sqrt (statLaw (m+1) F a))^2 ≤ C

end SparseColours
