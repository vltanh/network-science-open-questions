module

public import RangeTail.Rounding
public import RangeTail.Delayed

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace RangeTail

private def growth (u : ℕ) : ℝ := log (1 + log (u : ℝ))

private lemma log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (log y - log x) * x ≤ y - x := by
  have hu := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', div_sub_one hx.ne', le_div_iff₀ hx] at hu
  exact hu

private lemma growth_step {u : ℕ} (hu : 0 < u) :
    0 < growth (u+1) - growth u ∧
      (growth (u+1) - growth u) * (1 + log u) * u ≤ 1 := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (0 : ℝ) < u := by positivity
  have h0 := log_nonneg hu'
  have h1 := log_lt_log hu0 (show (u : ℝ) < u+1 by linarith)
  unfold growth
  rw [Nat.cast_succ]
  constructor
  · exact sub_pos.mpr (log_lt_log (by positivity) (by linarith))
  · have h2 := log_step (show 0 < 1 + log u by positivity)
      (show 0 < 1 + log ((u : ℝ)+1) by linarith)
    linarith [mul_le_mul_of_nonneg_right h2 hu0.le,
      log_step hu0 (show 0 < (u : ℝ) + 1 by positivity)]

private lemma growth_unbounded (B : ℝ) :
    ∃ U : ℕ, 0 < U ∧ B < ∑ u ∈ Icc 1 U, (growth (u+1) - growth u) := by
  obtain ⟨U,hU⟩ := exists_nat_gt (exp (exp B))
  have hu : 0 < U := by exact_mod_cast lt_trans (exp_pos _) hU
  refine ⟨U,hu,?_⟩
  rw [sum_Icc_sub hu growth, show growth 1 = 0 by simp [growth], sub_zero]
  have hU1 := (lt_log_iff_exp_lt (show (0:ℝ) < U+1 by positivity)).mpr
    (show exp (exp B) < (U : ℝ)+1 by linarith)
  unfold growth
  rw [Nat.cast_succ]
  exact (lt_log_iff_exp_lt (by linarith [exp_pos B])).mpr (by linarith)

private lemma cover_log {u : ℕ} {κ : ℝ} (hu : 0 < u) (hκ : 0 < κ) :
    log (1 + 1 / (κ / (u : ℝ))) ≤ (1 + log (1 + 1 / κ)) * (1 + log u) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h0 := log_nonneg hu'
  have h1 := log_nonneg (show (1:ℝ) ≤ 1+1/κ from le_add_of_nonneg_right (by positivity))
  have hx : 1 + 1 / (κ / (u : ℝ)) ≤ (u : ℝ) * (1 + 1/κ) := by
    rw [div_div_eq_mul_div, one_mul, mul_add, mul_one, mul_one_div]
    gcongr
  have hh := log_le_log (by positivity) hx
  rw [log_mul (by positivity) (by positivity)] at hh
  nlinarith

private lemma small_cover {u : ℕ} {κ γ A Λ : ℝ} (hu : 0 < u) (hκ : 0 < κ)
    (hγ : 0 < γ) (hA : 0 < A) (h1 : 3*κ ≤ Λ/4)
    (h2 : 2*A*γ*(1+log (1+1/κ)) ≤ Λ/4) (D : Type) [Fintype D]
    (m : ℕ) {n : ℝ} (hn : 0 ≤ n) (hd : (Fintype.card D : ℝ) ≤ 3*n)
    (hm : (m : ℝ) ≤ A*n) :
    ((cover D m (γ * (growth (u+1) - growth u))).card : ℝ) ≤
      exp (Λ / u * n / 2) := by
  let z := growth (u+1) - growth u
  have hz : 0 < z := (growth_step hu).1
  have hu' : (0 : ℝ) < u := by positivity
  have h0 := log_nonneg (show (1:ℝ) ≤ 1+1/κ from le_add_of_nonneg_right (by positivity))
  apply (cover_bound D m (γ*z) (div_pos hκ hu')).trans
  rw [exp_le_exp]
  have h3 : (Fintype.card D : ℝ) * log (1+κ/u) ≤ Λ / u * n / 4 := by
    calc
      _ ≤ 3*n * (κ/u) := by
        apply mul_le_mul hd _ (log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)
        linarith [log_le_sub_one_of_pos (show 0 < 1+κ/(u : ℝ) by positivity)]
      _ ≤ _ := by field_simp; linarith [mul_le_mul_of_nonneg_right h1 hn]
  have hp : 0 ≤ 1 + log (u : ℝ) := by
    have h : (1:ℝ) ≤ u := by exact_mod_cast hu
    linarith [log_nonneg h]
  have h4 : 2*(γ*z)*m * log (1+1/(κ/u)) ≤ Λ / u * n / 4 := by
    calc
      _ ≤ 2*(γ*z)*(A*n) * ((1+log (1+1/κ)) * (1+log u)) := by
        apply mul_le_mul _ (cover_log hu hκ)
          (log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)
        gcongr
      _ = 2*A*γ*(1+log (1+1/κ)) * n * (z * (1+log u) * u) / u := by field_simp
      _ ≤ Λ / 4 * n * 1 / u := by
        have hx : 0 ≤ Λ / 4 := (by positivity : 0 ≤ 3*κ).trans h1
        gcongr
        exact (growth_step hu).2
      _ = _ := by ring
  linarith

/-- Parameters of a single lag, with the logarithmic cost of enumerating its budgets. -/
structure Scale (A ρ : ℝ) (K u : ℕ) (δ q : ℝ) : Prop where
  pos : 0 < u
  delta : 0 < δ
  accuracy : 2 * δ * A ≤ ρ^2
  qpos : 0 < q
  qle : q ≤ 1
  clip : q * δ ≤ 1
  cost : q * δ * (A + (2*u : ℕ) * (K : ℝ)) ≤ ρ
  count : ∀ (D : Type) [Fintype D] (m : ℕ) (n : ℝ), 0 ≤ n →
    (Fintype.card D : ℝ) ≤ 3*n → (m : ℝ) ≤ A*n →
    ((cover D m q).card : ℝ) ≤ exp (rate A ρ u * n / 2)

/-- A finite interval of lags has enough total clipping mass to amortize the marked returns. See `lem:scales`. -/
theorem scales {A ρ : ℝ} (hA : 1 ≤ A) (hρ : 0 < ρ) (K : ℕ) :
    ∃ (δ : ℝ) (q : ℕ → ℝ) (U : ℕ), 0 < U ∧
      K * A + 1 < ρ * ∑ u ∈ Icc 1 U, q u * δ ∧
      ∀ u > 0, Scale A ρ K u δ (q u) := by
  have ha : 0 < A := by linarith
  let δ := ρ^2 / (2*A)
  let Λ := ρ^2 / (32 * exp 2 * A)
  let κ := Λ / 12
  have hδ : 0 < δ := by unfold δ; positivity
  have hΛ : 0 < Λ := by unfold Λ; positivity
  have hκ : 0 < κ := by unfold κ; positivity
  let B := 1 + log (1 + 1 / κ)
  have hB : 0 < B := by
    unfold B
    linarith [log_nonneg (show (1:ℝ) ≤ 1+1/κ from le_add_of_nonneg_right (by positivity))]
  let γ := min (min 1 (1/δ)) (min (ρ / (δ * (A+2*K))) (Λ / (8*A*B)))
  have hγ : 0 < γ := by unfold γ; positivity
  have hg1 : γ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hg2 : γ * δ ≤ 1 :=
    (le_div_iff₀ hδ).mp ((min_le_left _ _).trans (min_le_right _ _))
  have hg3 : γ * (δ * (A + 2*K)) ≤ ρ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hg4 : γ * (8*A*B) ≤ Λ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  let q (u : ℕ) := γ * (growth (u+1) - growth u)
  obtain ⟨U,hU,hs⟩ := growth_unbounded ((K*A+1)/(ρ*γ*δ))
  refine ⟨δ,q,U,hU,?_,?_⟩
  · unfold q
    rw [← sum_mul, ← mul_sum]
    linarith [(div_lt_iff₀ (by positivity : 0 < ρ*γ*δ)).mp hs]
  intro u hu
  have h1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨h2,h3⟩ := growth_step hu
  have h4 : q u * u ≤ γ := by
    have h5 : (growth (u+1) - growth u) * u ≤ 1 := by
      linarith [mul_nonneg (mul_nonneg h2.le (log_nonneg h1)) (Nat.cast_nonneg (α := ℝ) u)]
    unfold q
    exact (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left h5 hγ.le).trans_eq (mul_one _))
  have hq : 0 < q u := mul_pos hγ h2
  have hqγ : q u ≤ γ := le_trans (by nlinarith) h4
  refine ⟨hu,hδ,?_,hq,hqγ.trans hg1,?_,?_,?_⟩
  · unfold δ
    field_simp
    exact le_rfl
  · exact (mul_le_mul_of_nonneg_right hqγ hδ.le).trans hg2
  · push_cast
    linarith [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 2 * δ * K),
      mul_le_mul_of_nonneg_right hqγ (by positivity : 0 ≤ δ * A)]
  · intro D inst m n hn hd hm
    have he : rate A ρ u = Λ / u := by unfold rate Λ; ring
    rw [he]
    exact small_cover hu hκ hγ ha (by unfold κ; linarith)
      (by change 2*A*γ*B ≤ Λ/4; linarith) D m hn hd hm

end RangeTail
