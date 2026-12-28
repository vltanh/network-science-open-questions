module

public import DeficiencyTime.Reversal

@[expose] public section
open Finset Function Filter Topology
open scoped Classical
noncomputable section

namespace DeficiencyTime


/-- Fixed shifts of the tree power preserve the normalized coefficient limit. See `lem:shift`. -/
theorem shift (u : ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0)) (hc : ∀ k, Tendsto (fun n => C n 0 k) atTop (𝓝 1))
    (hs : ∀ n i k, C n (i+1) k = C n i k - u n * C n i (k+1)) (i k : ℕ) :
    Tendsto (fun n => C n i k) atTop (𝓝 1) := by
  induction i generalizing k with
  | zero => exact hc k
  | succ i ih =>
    simp_rw [hs]
    simpa using (ih k).sub (hu.mul (ih (k+1)))

/-- The static density and mark count give the normalized first crossing density. See `lem:local`. -/
theorem localLimit (h : ℕ) (c t : ℝ) (ht : 0 < t)
    (m x b f g : ℕ → ℝ) (hm : Tendsto m atTop (𝓝 (1/2)))
    (hx : Tendsto x atTop (𝓝 t)) (hb : Tendsto b atTop (𝓝 (4*h)))
    (hf : Tendsto f atTop (𝓝 c)) (hg : Tendsto g atTop (𝓝 1)) :
    Tendsto (fun n => f n * b n * g n / (2 * x n * m n)) atTop (𝓝 (4*h*c/t)) := by
  have hden := ((tendsto_const_nhds (x := (2:ℝ))).mul hx).mul hm
  have he := ((hf.mul hb).mul hg).div hden (by positivity)
  convert he using 2
  ring

/-- Local agreement and concentration of the target give a global error bound. See `lem:exhaust`. -/
theorem exhaust {I : Type} [Fintype I] (p q : I → ℝ) (s : Finset I)
    (e d : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∑ i, p i ≤ 1) (hv : ∑ i, q i ≤ 1)
    (he : ∑ i ∈ s, |p i - q i| ≤ e) (hd : 1-d ≤ ∑ i ∈ s, q i) :
    ∑ i, |p i - q i| ≤ 2*(e+d) := by
  have hdiff : |(∑ i ∈ s, p i) - ∑ i ∈ s, q i| ≤ e := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans he
  have hc : ∑ i ∈ sᶜ, |p i - q i| ≤ (∑ i ∈ sᶜ, p i) + ∑ i ∈ sᶜ, q i := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simpa [abs_of_nonneg (hp i), abs_of_nonneg (hq i)] using abs_sub (p i) (q i)
  rw [← sum_add_sum_compl s]
  linarith only [hc, (abs_sub_le_iff.mp hdiff).2, he, hd, hu, hv, sum_add_sum_compl s p,
    sum_add_sum_compl s q]

/-- The double loss weight divided by the ordinary weight on the excess scale. See `lem:ratio`. -/
theorem ratio (j : ℕ) (hj : 0 < j) (a : ℝ) (ha : 0 < a)
    (b c r : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 (4*j)))
    (hc : Tendsto c atTop (𝓝 (8*j*((j:ℝ)-1)/6))) (hr : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n => c n / (b n * r n)) atTop (𝓝 (((j:ℝ)-1)/(3*a))) := by
  have he := hc.div (hb.mul hr) (by positivity)
  convert he using 2
  have hj' : (j:ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Quadratic control of a lower tail bounds its reciprocal moment. See `lem:recip`. -/
theorem reciprocal (p : ℕ → ℝ) (C : ℝ) (K : ℕ) (hC : 0 ≤ C)
    (hp : ∀ k ≤ K, ∑ i ∈ range k, p (i+1) ≤ C*k^2) :
    ∑ i ∈ range K, p (i+1) / (i+1:ℝ) ≤ 2*C*K := by
  let F (k : ℕ) := ∑ i ∈ range k, p (i+1)
  have hu (k : ℕ) (hk : k ≤ K) :
      F k / (k+1:ℝ) ≤ C*k := by
    rw [div_le_iff₀ (by positivity)]
    apply (hp k hk).trans
    nlinarith [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) k)]
  have h (k : ℕ) (hk : k ≤ K) :
      (∑ i ∈ range k, p (i+1)/(i+1:ℝ)) - F k / (k+1:ℝ) ≤ C*k := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      have hstep : F (k+1) / ((k+1:ℝ)*(k+2)) ≤ C := by
        rw [div_le_iff₀ (by positivity)]
        have hp' := hp (k+1) hk
        push_cast at hp'
        apply hp'.trans
        nlinarith [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) k)]
      have hid : F (k+1) = F k + p (k+1) := sum_range_succ _ _
      rw [sum_range_succ, Nat.cast_succ]
      convert add_le_add (ih (by omega)) hstep using 1
      · rw [hid]
        field_simp
        ring
      · ring
  linarith only [hu K le_rfl, h K le_rfl]

end DeficiencyTime
