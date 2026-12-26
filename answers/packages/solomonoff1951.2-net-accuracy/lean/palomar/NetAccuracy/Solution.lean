module

public import NetAccuracy.Roots

public section

open Finset NetAccuracy
open scoped BigOperators

namespace NetAccuracyChallenge

variable {n : ℕ} [NeZero n]

/-- Deleting a target expresses the entire mean deficit by the draw budget
of the reduced net. -/
theorem deletion (d : Fin (n+1) → ℕ) (t : ℕ) :
    (n : ℝ) + 1 - mean d (t+1) = missed d t := by
  exact NetAccuracy.deletion d t

omit [NeZero n] in
/-- The reached vertices use at most the mean degree times their expected
count in the reduced net. -/
theorem budget_bound (d : Fin (n+1) → ℕ) (t : ℕ) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 w : Tape n (∑ i, d i),
      (used (d ∘ σ) (visits (small n) w) t : ℝ)) ≤
      density d * expected (small n) d t := by
  exact NetAccuracy.budget_bound d t

/-- Whenever some line is available, increasing the population strictly
increases the expected number reached after any positive time. -/
theorem deletion_strict (d : Fin (n+1) → ℕ) (t : ℕ) (hd : 0 < ∑ i, d i) :
    expected (small n) d (t+1) < mean d (t+1) := by
  exact NetAccuracy.deletion_strict d t hd

/-- The scalar update is an upper bound at every depth. -/
theorem step_upper (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d (t+1) ≤ update n (density d) (mean d t) := by
  exact NetAccuracy.step_upper d t

/-- From the second step onward the update strictly overestimates the mean
whenever the total number of lines is positive. -/
theorem step_strict (d : Fin (n+1) → ℕ) (t : ℕ) (hd : 0 < ∑ i, d i) :
    mean d (t+2) < update n (density d) (mean d (t+1)) := by
  exact NetAccuracy.step_strict d t hd

/-- Iterating the approximation gives a uniform upper bound at all depths. -/
theorem prediction_upper (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d t ≤ prediction n (density d) t := by
  exact NetAccuracy.prediction_upper d t

/-- A fixed point above the seed count strictly bounds the true mean after
the second step. -/
theorem fixed_upper (d : Fin (n+1) → ℕ) (t : ℕ) (hd : 0 < ∑ i, d i)
    (r : ℝ) (hr : 1 ≤ r) (heq : update n (density d) r = r) :
    mean d (t+2) < r := by
  exact NetAccuracy.fixed_upper d t hd r hr heq

/-- Sampling ordinary line destinations gives the ticket exploration mean. -/
theorem word_bridge (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d t = 𝔼 σ : Equiv.Perm (Fin (n+1)), 𝔼 u : Fin (∑ i, d i) → Fin (n+1),
      (reached (d ∘ σ) (discoveries u) t : ℝ) := by
  exact NetAccuracy.word_bridge d t

/-- A short random mapping chain bounds the expected fraction reached if
few vertices send more than one line. -/
theorem birthday (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d t ^ 2 ≤ 2 * ((n : ℝ)+1) * ((hubs d : ℝ)+1)^2 := by
  exact NetAccuracy.birthday d t

omit [NeZero n] in
/-- A second moment bound for random degree prefixes. -/
theorem prefix_moment (d : Fin (n+1) → ℕ) (B : ℕ) (hd : ∀ i, d i ≤ B)
    (r : ℕ) (hr : r ≤ n+1) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), ((budget (d ∘ σ) r : ℝ) - r * density d)^2) ≤
      r * (B * density d) := by
  exact NetAccuracy.prefix_moment d B hd r hr

/-- A second moment bound for the number of discovered vertices. -/
theorem occupancy_moment (m j : ℕ) (hj : j ≤ m) :
    (𝔼 w : Tape n m, ((visits (large n) w j : ℝ) - occupancy n j)^2) ≤ j := by
  exact NetAccuracy.occupancy_moment m j hj

/-- Finite lower bound for degree lists with at least one line per vertex. -/
theorem positive_lower (d : Fin (n+1) → ℕ) (B K R : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hK : 2 ≤ K) (hr : 2*K ≤ R) (hR : R ≤ n)
    (hd : ∀ i, 1 ≤ d i) (hb : ∀ i, d i ≤ B) (h : Margin n K R (density d) δ) :
    (R : ℝ) * (1 - (2*K : ℝ)*(2*K+1)/(2*((n : ℝ)+1)) -
      2*((B : ℝ)+1)*density d/(δ^3*((K : ℝ)-1))) ≤ mean d (n+1) := by
  exact NetAccuracy.positive_lower d B K R δ hδ hδ' hK hr hR hd hb h

section Asymptotics

open Filter Topology Real

variable {a r b : ℝ}

/-- The curve has exactly one positive fixed point for each supercritical density. -/
theorem root (ha : 1 < a) : ∃! r : ℝ, 0 < r ∧ r = 1 - exp (-a*r) := by
  exact NetAccuracy.root ha

/-- At positive density the scalar recursion has one positive fixed point. -/
theorem prediction_root (n : ℕ) [NeZero n] (ha : 0 < a) :
    ∃! r : ℝ, 1 ≤ r ∧ update n a r = r := by
  exact NetAccuracy.prediction_root n ha

/-- The finite positive fixed points converge to the positive branch. -/
theorem prediction_limit (A P : ℕ → ℝ) (ha : 1 < a) (hr : 0 < r)
    (he : r = 1-exp (-a*r)) (hd : Tendsto A atTop (𝓝 a))
    (hp : ∀ i, 1 ≤ P i) (h : ∀ i, update (i+1) (A i) (P i) = P i) :
    Tendsto (fun i => P i / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 r) := by
  exact NetAccuracy.prediction_limit A P ha hr he hd hp h

variable (d : (i : ℕ) → Fin (i+1+1) → ℕ)

/-- Any constant larger than the positive root eventually bounds the mean
fraction, regardless of the degree allocation. -/
theorem eventually_upper (ha : 1 < a) (hr : 0 < r) (he : r = 1-Real.exp (-a*r))
    (hd : Tendsto (fun i => density (d i)) atTop (𝓝 a)) (hb : r < b) :
    ∀ᶠ i in atTop, mean (d i) (i+1+1) / (((i+1 : ℕ) : ℝ)+1) < b := by
  exact NetAccuracy.eventually_upper d ha hr he hd hb

/-- The positive root is the exact large-population limit for all prescribed
positive lists with limiting mean a and a cap of order o(sqrt(population)). -/
theorem sharp_limit (B : ℕ → ℕ) (ha : 1 < a) (hr : 0 < r)
    (he : r = 1-Real.exp (-a*r)) (hd : Tendsto (fun i => density (d i)) atTop (𝓝 a))
    (hB : ∀ i j, d i j ≤ B i) (h1 : ∀ i j, 1 ≤ d i j)
    (hcap : Tendsto (fun i => ((B i : ℝ)+1)^2 / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => mean (d i) (i+1+1) / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 r) := by
  exact NetAccuracy.sharp_limit d B ha hr he hd hB h1 hcap

/-- Sparse branching forces a zero limit regardless of the number of lines
on the branching vertices. -/
theorem sparse_limit
    (h : Tendsto (fun i => ((hubs (d i) : ℝ)+1)^2 / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun i => mean (d i) (i+1+1) / (((i+1 : ℕ) : ℝ)+1)) atTop (𝓝 0) := by
  exact NetAccuracy.sparse_limit d h

end Asymptotics

end NetAccuracyChallenge
