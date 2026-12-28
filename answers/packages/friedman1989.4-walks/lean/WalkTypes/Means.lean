module

public import WalkTypes.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace WalkTypes

private theorem lower (p : ℕ → ℕ → ℝ) (b : ℕ) (z C d v : ℝ) (f : ℕ → ℝ)
    (hp : ∀ t k, 0 ≤ p t k) (hs : ∀ t, avg p t (fun _ => 1) = 1)
    (hz : 0 < z) (hc : 0 ≤ C)
    (hm : Tendsto (fun L => avg p (b*L) (fun k => z^k)) atTop (𝓝 0))
    (ht : Tendsto (fun L => avg p (b*L) f - v) atTop (𝓝 0))
    (hf : ∀ᶠ k in atTop, d ≤ f k + C * z^k) : d ≤ v := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  let a := fun k => |(d - f k) / z^k|
  let D := C + ∑ k ∈ range N, a k
  have hh (k : ℕ) : d ≤ f k + D*z^k := by
    by_cases hk : k < N
    · have ha : (d - f k) / z^k ≤ D :=
        (le_abs_self _).trans ((single_le_sum (f := a) (fun _ _ => abs_nonneg _)
          (mem_range.mpr hk)).trans (le_add_of_nonneg_left hc))
      linarith [(div_le_iff₀ (pow_pos hz k)).mp ha]
    · exact (hN k (not_lt.mp hk)).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          (sum_nonneg fun _ _ => abs_nonneg _)) (pow_pos hz k).le) _)
  have hh' (L : ℕ) :
      d - v ≤ avg p (b*L) f - v + D * avg p (b*L) (fun k => z^k) := by
    have h : d * avg p (b*L) (fun _ => 1) ≤
        avg p (b*L) f + D * avg p (b*L) (fun k => z^k) := by
      unfold avg
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [mul_one, mul_comm d, mul_left_comm D, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hh k) (hp _ _)
    rw [hs, mul_one] at h
    linarith
  have H := ge_of_tendsto (ht.add (hm.const_mul D)) (Eventually.of_forall hh')
  linarith

/-- A polynomial is determined by the limit of its averages over escaping lengths. See `lem:identify`. -/
theorem identify (p : ℕ → ℕ → ℝ) (b : ℕ) (z C v : ℝ)
    (P : Polynomial ℝ) (f : ℕ → ℝ)
    (hp : ∀ t k, 0 ≤ p t k) (hs : ∀ t, avg p t (fun _ => 1) = 1)
    (hz : 0 < z) (hc : 0 ≤ C)
    (hm : Tendsto (fun L => avg p (b*L) (fun k => z^k)) atTop (𝓝 0))
    (hf : ∀ k : ℕ, |f k - P.eval (k : ℝ)| ≤ C * z^k)
    (ht : Tendsto (fun L => avg p (b*L) f - v) atTop (𝓝 0)) :
    P = Polynomial.C v := by
  have hup (d : ℝ) (h : ∀ᶠ k : ℕ in atTop, d ≤ P.eval (k : ℝ)) : d ≤ v := by
    refine lower p b z C d v f hp hs hz hc hm ht ?_
    filter_upwards [h] with k hk
    linarith [(abs_le.mp (hf k)).1]
  have hdn (d : ℝ) (h : ∀ᶠ k : ℕ in atTop, P.eval (k : ℝ) ≤ d) : v ≤ d := by
    apply neg_le_neg_iff.mp
    refine lower p b z C (-d) (-v) (fun k => -f k) hp hs hz hc hm ?_ ?_
    · simpa [avg, sub_eq_add_neg, add_comm] using ht.neg
    · filter_upwards [h] with k hk
      linarith [(abs_le.mp (hf k)).2]
  have hd : P.degree ≤ 0 := by
    by_contra! hd
    rcases le_total 0 P.leadingCoeff with h | h
    · have hl := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hd h).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      linarith [hup (v+1) (hl.eventually (eventually_ge_atTop (v+1)))]
    · have hl := (Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hd h).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      linarith [hdn (v-1) (hl.eventually (eventually_le_atBot (v-1)))]
  have hs' : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hd
  have hv : P.coeff 0 = v := by
    apply le_antisymm
    · exact hup _ (Eventually.of_forall fun k => by rw [hs', Polynomial.eval_C]; simp)
    · exact hdn _ (Eventually.of_forall fun k => by rw [hs', Polynomial.eval_C]; simp)
  exact hs'.trans (congrArg Polynomial.C hv)

end WalkTypes
