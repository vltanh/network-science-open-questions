module

public import MayerRatios.Gas
public import MayerRatios.Balanced

/-! Finite enclosures for the growth rate from concatenation and balanced cuts. -/

@[expose] public section

namespace MayerRatios.Quant

open Filter Topology Finset
open scoped BigOperators Classical

noncomputable section


private theorem powerCap {u : ℕ → ℝ}
    (pos : ∀ n, 0 < u n) (zero : u 0 = 1)
    (join : ∀ i j, u i * u j ≤ u (i+j))
    (cap : ∀ n, u n ≤ Real.exp (n+1:ℝ)) (n : ℕ) :
    Real.log (u n) ≤ n := by
  have hpow (k : ℕ) : u n ^ k ≤ u (k * n) := by
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_right ih (pos n).le).trans (join _ _)
  by_contra! h
  have hpos := sub_pos.mpr h
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (Real.log (u n) - n))
  have he := Real.log_le_log (pow_pos (pos n) k) ((hpow k).trans (cap _))
  rw [Real.log_pow, Real.log_exp, Nat.cast_mul] at he
  linarith [(div_lt_iff₀ hpos).mp hk]

private theorem normalizedCut {u : ℕ → ℝ} {g : ℝ} (hg : 0 < g)
    (cut : ∀ n : ℕ, 2 ≤ n →
      u n ≤ ∑ i ∈ splitSizes n, ((n:ℝ)-i+1) * u i * u (n-i)) :
    ∀ n : ℕ, 2 ≤ n →
      u n / g ^ n ≤ ∑ i ∈ splitSizes n, ((n:ℝ)-i+1) * (u i / g ^ i) *
        (u (n-i) / g ^ (n-i)) := by
  intro n hn
  refine (div_le_div_of_nonneg_right (cut n hn) (pow_pos hg n).le).trans ?_
  rw [Finset.sum_div]
  refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
  have hin : i ≤ n := by
    simp only [splitSizes, Finset.mem_Icc] at hi
    omega
  rw [← mul_div_assoc _ (u i) (g ^ i), div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hin]

/-- The truncated search controls the asymptotic rate and the loss at each index. -/
theorem growthBounds
    (hInitial : ∀ {d : ℕ}, 0 < d → ∀ {f : Space d → ℝ}, Repulsive f →
      rooted f 0 = 1 ∧ rooted f 1 = 1 ∧ 9/8 ≤ rooted f 2)
    (hTrees : ∀ {d : ℕ} {f : Space d → ℝ}, Repulsive f →
      (∀ i j, rooted f i * rooted f j ≤ rooted f (i+j)) ∧
      (∀ n : ℕ, 2 ≤ n →
        rooted f n ≤ ∑ i ∈ splitSizes n, ((n:ℝ)-i+1) * rooted f i * rooted f (n-i)))
    (_hCurvature : ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      (rooted f (n+1))^2 ≤ Real.exp (A / (n+1:ℝ)) * rooted f n * rooted f (n+2))
    (hCap : ∀ {d : ℕ} {f : Space d → ℝ}, Repulsive f → ∀ n : ℕ,
      rooted f n ≤ Real.exp (n+1:ℝ))
    {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    Real.sqrt (9/8) ≤ growth f ∧ growth f ≤ Real.exp 1 ∧
    (∀ n : ℕ, 1 ≤ rooted f n ∧ rooted f n ≤ growth f ^ n) ∧
    (∀ K : ℕ, 0 < K → ∃ j : ℕ, K < 3*j ∧ j ≤ K ∧
      Real.log (growth f) ≤ Real.log (rooted f j) / j + allowance K) ∧
    ∀ n : ℕ, 1 ≤ n → n * Real.log (growth f) - Real.log (rooted f n) ≤
      (1 + Real.log n / Real.log (3/2)) * (6 * Real.log (n+1:ℝ) + 5) := by
  obtain ⟨h0, h1, h2⟩ := hInitial hd hf
  obtain ⟨join, cut⟩ := hTrees hf
  have one (n : ℕ) : 1 ≤ rooted f n := by
    induction n with
    | zero => exact h0.ge
    | succ n ih =>
      exact ih.trans (by simpa [h1] using join n 1)
  have pos (n : ℕ) : 0 < rooted f n := zero_lt_one.trans_le (one n)
  let S := {s : ℝ | ∃ n : ℕ, 0 < n ∧ s = Real.log (rooted f n) / n}
  have hmem (n : ℕ) (hn : 0 < n) : Real.log (rooted f n) / n ∈ S := ⟨n, hn, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem 1 zero_lt_one⟩
  have hub : 1 ∈ upperBounds S := by
    rintro _ ⟨n, hn, rfl⟩
    exact (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mpr
      (by simpa using powerCap pos h0 join (hCap hf) n)
  have hlog : Real.log (growth f) = sSup S := Real.log_exp _
  have hg : 0 < growth f := Real.exp_pos _
  have hupper (n : ℕ) : rooted f n ≤ growth f ^ n := by
    by_cases hn : n = 0
    · simp [hn,h0]
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hsup := le_csSup (show BddAbove S from ⟨1, hub⟩) (hmem n hn')
    rw [← hlog, div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast hn')] at hsup
    rw [← Real.log_le_log_iff (pos n) (pow_pos hg n), Real.log_pow, mul_comm]
    exact hsup
  refine ⟨(Real.sqrt_le_iff.mpr ⟨hg.le, h2.trans (hupper 2)⟩),
    Real.exp_le_exp.mpr (csSup_le hne hub), fun n => ⟨one n, hupper n⟩, ?_⟩
  let v := fun n => rooted f n / growth f ^ n
  have vpos (n : ℕ) : 0 < v n := div_pos (pos n) (pow_pos hg n)
  have vmax (n : ℕ) : v n ≤ 1 := (div_le_one (pow_pos hg n)).mpr (hupper n)
  have vsplit (i j : ℕ) : v i * v j ≤ v (i+j) := by
    unfold v
    rw [div_mul_div_comm, pow_add]
    exact div_le_div_of_nonneg_right (join i j) (by positivity)
  have vlog (n : ℕ) : Real.log (v n) =
      Real.log (rooted f n) - n * Real.log (growth f) := by
    unfold v
    rw [Real.log_div (pos n).ne' (pow_pos hg n).ne', Real.log_pow]
  have vsharp (δ : ℝ) (hδ : 0 < δ) :
      ∃ n : ℕ, 1 ≤ n ∧ Real.exp (-δ * n) < v n := by
    obtain ⟨_, ⟨n, hn, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hδ)
    rw [← hlog, lt_div_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)] at hlt
    refine ⟨n, hn, ?_⟩
    rw [← Real.log_lt_log_iff (Real.exp_pos _) (vpos n), Real.log_exp, vlog]
    linarith
  have vcut := normalizedCut hg cut
  constructor
  · intro K hK
    obtain ⟨j, hj, hj', _, hr⟩ := scale_bound vpos vmax vsplit vsharp vcut hK
    have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    refine ⟨j, hj, hj', ?_⟩
    rw [rate, vlog, div_le_iff₀ hj₀] at hr
    rw [← sub_le_iff_le_add, le_div_iff₀ hj₀]
    linarith
  · intro n hn
    have h := log_square_loss vpos vmax vsplit vsharp vcut hn
    rw [vlog, neg_sub] at h
    exact h

end

end MayerRatios.Quant
