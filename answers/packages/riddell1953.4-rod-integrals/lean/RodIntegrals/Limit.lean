module

public import RodIntegrals.Occupancy

/-! Uniform asymptotics for an arbitrary sequence of input graphs. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n q : ℕ}


open Real Filter Topology

/-- The automatic cutoff works as soon as the mean load reaches 18 log q. -/
theorem window_bound (G : SimpleGraph (Fin n)) (o : Fin n) (q : ℕ)
    (hq : 0 < q) (hs : 18 * (q : ℝ) * log q ≤ n) :
    1 - ((q : ℝ)⁻¹) ^ 2 ≤ approxVolume G o q (window n q) / exactVolume G o ∧
      approxVolume G o q (window n q) / exactVolume G o ≤ 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (o.isLt.trans_le' (Nat.zero_le _))
  have hl := log_natCast_nonneg q
  have hp : 0 ≤ 18 * (q : ℝ) * log q / n := by positivity
  refine uniform_bound G o q _ hq _ (sqrt_nonneg _) ?_ (Nat.le_ceil _) ?_
  · rwa [sqrt_le_one, div_le_iff₀ hn, one_mul]
  · rw [sq_sqrt hp, div_mul_cancel₀ _ hn.ne']

variable {N Q : ℕ → ℕ}

private theorem small_load_error
    (hs : Tendsto (fun i => (Q i : ℝ) * log (Q i) / N i) atTop (𝓝 0)) :
    Tendsto (fun i => 18 * (Q i : ℝ) * log (Q i) / N i) atTop (𝓝 0) := by
  simpa only [← mul_div_assoc, ← mul_assoc, mul_zero] using hs.const_mul 18

/-- The retained volume is a relative equivalent along every graph sequence
under q → ∞ and q log q = o(n). -/
theorem graphwise_limit (G : ∀ i, SimpleGraph (Fin (N i))) (o : ∀ i, Fin (N i))
    (hq : Tendsto Q atTop atTop)
    (hs : Tendsto (fun i => (Q i : ℝ) * log (Q i) / N i) atTop (𝓝 0)) :
    Tendsto (fun i => approxVolume (G i) (o i) (Q i) (window (N i) (Q i)) /
      exactVolume (G i) (o i)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun i => 1 - ((Q i : ℝ)⁻¹) ^ 2) atTop (𝓝 1) := by
    have hQ : Tendsto (fun i => (Q i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hq
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hQ.inv_tendsto_atTop.pow 2)
  have hev : ∀ᶠ i in atTop,
      1 - ((Q i : ℝ)⁻¹) ^ 2 ≤ approxVolume (G i) (o i) (Q i) (window (N i) (Q i)) /
      exactVolume (G i) (o i) ∧
      approxVolume (G i) (o i) (Q i) (window (N i) (Q i)) / exactVolume (G i) (o i) ≤ 1 := by
    filter_upwards [hq.eventually (eventually_gt_atTop 0),
      (small_load_error hs).eventually_le_const zero_lt_one] with i hi hi'
    have hn : 0 < (N i : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (o i).isLt
    rw [div_le_iff₀ hn, one_mul] at hi'
    exact window_bound (G i) (o i) _ hi hi'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2)

/-- The window is asymptotically the mean bin load. -/
theorem window_scale (hn : ∀ i, 0 < N i) (hq : Tendsto Q atTop atTop)
    (hs : Tendsto (fun i => (Q i : ℝ) * log (Q i) / N i) atTop (𝓝 0)) :
    Tendsto (fun i => (window (N i) (Q i) : ℝ) / (N i / (Q i : ℝ)))
      atTop (𝓝 1) := by
  have hQ : Tendsto (fun i => (Q i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hq
  have hfrac : Tendsto (fun i => (Q i : ℝ) / N i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [(tendsto_log_atTop.comp hQ).eventually (eventually_ge_atTop 1)] with i hi
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hi) (by positivity)
  let z (i : ℕ) := 1 + sqrt (18 * (Q i : ℝ) * log (Q i) / N i)
  have hlim : Tendsto z atTop (𝓝 1) := by
    simpa [z] using (tendsto_const_nhds (x := (1 : ℝ))).add (small_load_error hs).sqrt
  have htot : Tendsto (fun i => z i + (Q i : ℝ) / N i) atTop (𝓝 1) := by
    simpa using hlim.add hfrac
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim htot ?_ ?_
  · filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
    have hni := hn i
    rw [le_div_iff₀ (by positivity : 0 < N i / (Q i : ℝ))]
    exact Nat.le_ceil _
  · filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
    have hni := hn i
    rw [div_le_iff₀ (by positivity : 0 < N i / (Q i : ℝ)), add_mul, div_mul_div_cancel₀
      (show (N i : ℝ) ≠ 0 by positivity), div_self (by positivity : (Q i : ℝ) ≠ 0)]
    exact (Nat.ceil_lt_add_one (show 0 ≤ z i * (N i / (Q i : ℝ)) by unfold z; positivity)).le

end

end RodIntegrals
