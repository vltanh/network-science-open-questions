module

public import RodIntegrals.Cells

public section

open SimpleGraph RodIntegrals

namespace RodIntegralsChallenge

open RodIntegrals SimpleGraph Finset Filter Topology Real
open scoped BigOperators Classical

variable {n q : ℕ} {G : SimpleGraph (Fin n)}
variable {N Q : ℕ → ℕ}
variable (R : Fin n → Fin n → Prop) (c : Fin n → Fin n)

/-- A fixed anchor rank gives the published denominator (n − 1)!. -/
theorem normalization (hG : G.Connected) (o : Fin n) :
    exactVolume G o = pinnedVolume G o := by
  exact RodIntegrals.normalization hG o

/-- The full joint occupancy law for any test function of the histogram. -/
theorem histogram (G : SimpleGraph (Fin n)) (o : Fin n) (F : (Fin q → ℕ) → ℝ) :
    (∑ b : Bins n q, ∑ h : Heights n, ∑ ρ : Ranks n,
      if Refined G o h b ρ then F (load b) else 0) =
      count G o * ∑ w : Bins n q, F (load w) := by
  exact RodIntegrals.histogram G o F

/-- Extension probabilities multiply for blocks containing all the constraints. -/
theorem extension_product (hc : ∀ i k, R i k → c i = c k) :
    (∑ π : Ranks n, if ∀ i k, R i k → π i < π k then (1 : ℝ) else 0) =
      n.factorial * ∏ j, extensionFraction R c j := by
  exact RodIntegrals.extension_product R c hc

/-- The order problem at every block of a retained cell has size at most r. -/
theorem block_size (G : SimpleGraph (Fin n)) (q : ℕ) (a : Fin n → ℕ)
    (r : ℕ) (hs : Small G q a r) (j : Fin n) :
    Fintype.card (Block (label (Active G q a)) j) ≤ r := by
  exact RodIntegrals.block_size G q a r hs j

/-- The local formula equals the globally ranked chamber sum. -/
theorem local_formula (G : SimpleGraph (Fin n)) (o : Fin n) (q r : ℕ) :
    localVolume G o q r = approxVolume G o q r := by
  exact RodIntegrals.local_formula G o q r

/-- The relative truncation loss is at most the probability of overloading a
bin in the uniform independent allocation model. -/
theorem cutoff_bounds (G : SimpleGraph (Fin n)) (o : Fin n) (q r : ℕ) (hq : 0 < q) :
    1 - overflow n q r ≤ approxVolume G o q r / exactVolume G o ∧
      approxVolume G o q r / exactVolume G o ≤ 1 := by
  exact RodIntegrals.cutoff_bounds G o q r hq

/-- Finite relative guarantee for the local formula with the pinned normalization. -/
theorem local_window {G : SimpleGraph (Fin n)} (hG : G.Connected) (o : Fin n) (q : ℕ)
    (hq : 0 < q) (hs : 18 * (q : ℝ) * Real.log q ≤ n) :
    1 - ((q : ℝ)⁻¹) ^ 2 ≤ localVolume G o q (window n q) / pinnedVolume G o ∧
      localVolume G o q (window n q) / pinnedVolume G o ≤ 1 := by
  exact RodIntegrals.local_window hG o q hq hs

/-- The window is asymptotically the mean bin load. -/
theorem window_scale (hn : ∀ i, 0 < N i) (hq : Tendsto Q atTop atTop)
    (hs : Tendsto (fun i => (Q i : ℝ) * log (Q i) / N i) atTop (𝓝 0)) :
    Tendsto (fun i => (window (N i) (Q i) : ℝ) / (N i / (Q i : ℝ)))
      atTop (𝓝 1) := by
  exact RodIntegrals.window_scale hn hq hs

/-- A relative equivalent for all connected graph sequences. -/
theorem local_limit {N Q : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (N i)))
    (hG : ∀ i, (G i).Connected) (o : ∀ i, Fin (N i)) (hq : Tendsto Q atTop atTop)
    (hs : Tendsto (fun i => (Q i : ℝ) * Real.log (Q i) / N i) atTop (𝓝 0)) :
    Tendsto (fun i => localVolume (G i) (o i) (Q i) (window (N i) (Q i)) /
      pinnedVolume (G i) (o i)) atTop (𝓝 1) := by
  exact RodIntegrals.local_limit G hG o hq hs

theorem complete_volume (o : Fin n) : exactVolume ⊤ o = n := by
  exact RodIntegrals.complete_volume o

/-- A bin of size m contributes m retained cuts for m ≤ r and one otherwise. -/
theorem complete_law (o : Fin n) (q r : ℕ) (hr : 1 ≤ r) :
    approxVolume ⊤ o q r =
      (∑ w : Bins n q, ∑ j, if load w j ≤ r then (load w j : ℝ) else 1) / (q : ℝ) ^ n := by
  exact RodIntegrals.complete_law o q r hr

/-- A cutoff below (1 − ε)n/q loses at least fraction ε on the complete graph. -/
theorem sharp_window (o : Fin n) (q r : ℕ) (hq : 0 < q) (hr : 1 ≤ r) :
    approxVolume ⊤ o q r / exactVolume ⊤ o ≤ (q : ℝ) * r / n := by
  exact RodIntegrals.sharp_window o q r hq hr

end RodIntegralsChallenge
