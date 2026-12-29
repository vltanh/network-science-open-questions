module

public import Excess.Drift

@[expose] public section
open Finset Filter Set Topology
open scoped Classical
noncomputable section

namespace Excess



private theorem squeezeMean (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (x : ℝ) (n : ℕ) (hn : 3 ≤ n) :
    1 - mass T x 0 + 5/77 * mass T x 2 - T n x ≤
      ∑ i ∈ Finset.range n, m i * mass T x i ∧
    (∑ i ∈ Finset.range n, m i * mass T x i) ≤ m 3 * (1 - mass T x 0 - T n x) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h₁ := hp.pos x 1
    have h₂ := hp.pos x 2
    norm_num [sum_range_succ, hm.zero, hm.one, hm.two, hm.three, mass, hp.full] at *
    constructor <;> linarith
  | succ k hk ih =>
    have h₁ := mul_le_mul_of_nonneg_right (hm.lower k (by omega)) (hp.pos x k).le
    have h₂ := mul_le_mul_of_nonneg_right (upper m hm k).2 (hp.pos x k).le
    have h₃ : mass T x k = T k x - T (k+1) x := rfl
    rw [sum_range_succ]
    constructor
    · linarith [ih.1]
    · linarith [ih.2, congrArg (fun a => m 3 * a) h₃]

/-- The zero and two excess probabilities bound the mixture from below. See `lem:bounds`. -/
theorem bounds (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I) (x : ℝ) :
    1 - mass T x 0 + 5/77 * mass T x 2 ≤ I x ∧ I x < 1 + 1130/17017 := by
  have h := (hp.mean x).tendsto_sum_nat
  have ha := hp.tail x
  constructor
  · have hl := tendsto_const_nhds (x := 1 - mass T x 0 + 5/77 * mass T x 2)
      |>.sub ha
    rw [sub_zero] at hl
    exact le_of_tendsto_of_tendsto hl h ((eventually_ge_atTop 3).mono
      (fun n hn => (squeezeMean m T I hm hp x n hn).1))
  · have hu := ((tendsto_const_nhds (x := 1 - mass T x 0)).sub ha).const_mul (m 3)
    rw [sub_zero] at hu
    have hle := le_of_tendsto_of_tendsto h hu ((eventually_ge_atTop 3).mono
      (fun n hn => (squeezeMean m T I hm hp x n hn).2))
    rw [hm.three] at hle
    linarith [hp.pos x 0]

/-- Growth of the excess odds forces eventual overshoot and refutes monotonicity. See `thm:overshoot`. -/
theorem overshoot (m : ℕ → ℝ) (T : ℕ → ℝ → ℝ) (I : ℝ → ℝ)
    (hm : Profile m) (hp : Mixture m T I)
    (hg : Tendsto (fun x => mass T x 2 / mass T x 0) atTop atTop)
    (hi : Tendsto I atTop (𝓝 1)) :
    (∀ᶠ x in atTop, 1 < I x) ∧ ¬ Monotone I := by
  have h : ∀ᶠ x in atTop, 1 < I x := by
    filter_upwards [tendsto_atTop.mp hg 16] with x hx
    have hl := (bounds m T I hm hp x).1
    have ht := (le_div_iff₀ (hp.pos x 0)).mp hx
    linarith [hp.pos x 0]
  refine ⟨h, fun hmono => ?_⟩
  obtain ⟨x,hx⟩ := h.exists
  obtain ⟨y,hy,hle⟩ := ((hi.eventually_lt_const hx).and (eventually_ge_atTop x)).exists
  exact hy.not_ge (hmono hle)

end Excess
