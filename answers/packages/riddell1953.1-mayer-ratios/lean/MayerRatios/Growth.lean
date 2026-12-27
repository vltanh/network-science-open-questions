module

public import MayerRatios.Limit

/-! Joining at the critical normalization and the passage to Mayer coefficients. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {R t c q : ℝ} {a : ℕ × ℕ → ℝ} {v b : ℕ → ℝ}

/-- A sharp upper exponential rate for a supermultiplicative sequence
is its actual growth rate. -/
theorem slow_rate
    (pos : ∀ n, 0 < v n) (cap : ∀ n, v n ≤ 1)
    (split : ∀ i j, v i * v j ≤ v (i + j))
    (sharp : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < v n) :
    Tendsto (rate v) atTop (𝓝 0) := by
  let d := fun n => -Real.log (v n)
  have hsub : Subadditive d := by
    intro i j
    have h := Real.log_le_log (mul_pos (pos i) (pos j)) (split i j)
    rw [Real.log_mul (pos i).ne' (pos j).ne'] at h
    unfold d
    linarith
  have hnn (n : ℕ) : 0 ≤ d n / n :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (pos n).le (cap n))) (by positivity)
  have hb : BddBelow (Set.range fun n : ℕ => d n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hnn n
  have heq : hsub.lim = 0 := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨n, hn, hδ⟩ := sharp _ h
      have hh := Real.log_lt_log (Real.exp_pos _) hδ
      rw [Real.log_exp] at hh
      have hle := (le_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hn)).mp
        (hsub.lim_le_div hb (by omega : n ≠ 0))
      unfold d at hle
      linarith
    · rw [Subadditive.lim]
      apply le_csInf
      · exact ⟨d 1 / ((1 : ℕ) : ℝ), 1, Set.mem_Ici.mpr le_rfl, rfl⟩
      · rintro _ ⟨n, _, rfl⟩
        exact hnn n
  have h := hsub.tendsto_lim hb
  rw [heq] at h
  exact h

private theorem shift_factor :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n + 2)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have z : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have l : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub z
  refine l.congr fun n => ?_
  field_simp
  ring

/-- The analytic ratio conclusion for signed coefficients from the joining
and independent-site hypotheses, at a prescribed critical radius. -/
theorem mayer_ratio
    (hR : 0 < R) (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c) (hc' : c ≤ 1)
    (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ l, HasSum (term t a l) (normalized R b l))
    (pos : ∀ n, 0 < normalized R b n) (cap : ∀ n, normalized R b n ≤ 1)
    (split : ∀ i j, normalized R b i * normalized R b j ≤ normalized R b (i + j))
    (sharp : ∀ δ : ℝ, 0 < δ →
      ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < normalized R b n)
    (hq : 0 < q) (hq' : q < 1)
    (hr : ∀ᶠ n in atTop, rare t c a n ≤ q ^ n) :
    Tendsto (fun n => b (n + 2) / b (n + 1)) atTop (𝓝 (-R⁻¹)) := by
  have hs : Tendsto (fun n : ℕ => Real.log (normalized R b n) / n) atTop (𝓝 0) := by
    simpa [rate, neg_div] using (slow_rate pos cap split sharp).neg
  have h := ((mixture_ratio ht ht' hc hc' ha hv pos cap hs hq hq' hr).mul
    shift_factor).const_mul (-R⁻¹)
  rw [mul_one, mul_one] at h
  refine h.congr fun n => ?_
  have hb : b (n + 1) ≠ 0 := by
    intro hz
    have hn := pos n
    simp [normalized, hz] at hn
  simp only [normalized, Nat.cast_add, Nat.cast_one, pow_succ, show n + 2 = n + 1 + 1 by rfl]
  ring_nf
  field_simp
  ring

end

end MayerRatios
