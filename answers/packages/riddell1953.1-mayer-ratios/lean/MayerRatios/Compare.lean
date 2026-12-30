module

public import MayerRatios.CompareSeries
public import MayerRatios.TestIdentity
public import MayerRatios.Upward

@[expose] public section

namespace MayerRatios.Compare

open PowerSeries MeasureTheory
noncomputable section

/-- Coefficient comparison from the renewal and the gap of the two logarithmic derivatives. -/
lemma coefficient_bound {u v a l m : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (ha : ∀ n, 0 ≤ a n) (h₀ : a 0 = 1/2)
    (hr : Renews v a u) (hl : LogRates u l) (hm : LogRates v m)
    (hd : ∀ n, m n + u n / 2 ≤ l n) (n : ℕ) :
    convolution u u n + forward (convolution (convolution u u) u) n / 4 ≤
      (n+1:ℝ)*u (n+1) := by
  have h : Nonneg (2 * (mk l - mk m) - mk u) := by
    intro j
    rw [map_sub, coeff_ofNat_mul, map_sub, coeff_mk, coeff_mk, coeff_mk]
    linarith only [hd j]
  have hb := residual_nonneg (nonneg_mk hu) (nonneg_mk ha) ((coeff_mk _ _).trans h₀)
    (series_renewal hr) (series_logRate hl) (series_logRate hm) h n
  simp only [map_sub, coeff_ofNat_mul, series_mul, series_shift, coeff_derivative,
    coeff_mk] at hb
  linarith only [hb]

lemma half_ratio {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f) (i : Fin d) :
    (∫ x, f x * gateHalf i x) / mass f = 1/2 := by
  have he : (fun x => f x * gateHalf i x) = ShiftRoot.half i f := by
    funext x
    simp [gateHalf, ShiftRoot.half, mul_ite]
  rw [he, ShiftRoot.half_mass hf]
  have hp : 0 < mass f := hf.pos
  field_simp

/-- Coefficient form of U' ≥ U² + x U³/4. -/
theorem universalODE
    (hRenewal : ∀ {d : ℕ} {f g : Space d → ℝ}, Repulsive f → Gate g →
      ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧ A 0 = (∫ x, f x * g x) / mass f ∧
        Renews (gated f g) A (rooted f))
    (hRates : ∀ {d : ℕ} {f : Space d → ℝ}, Repulsive f → ∀ i : Fin d,
      ∃ L M : ℕ → ℝ, LogRates (rooted f) L ∧ LogRates (halfSeries f i) M ∧
        (∀ n, 0 ≤ M n) ∧ ∀ n, M n + rooted f n / 2 ≤ L n)
    {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    let u := rooted f
    convolution u u n + forward (convolution (convolution u u) u) n / 4 ≤
      (n+1:ℝ)*u (n+1) := by
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨A,ha,h₀,hr⟩ := hRenewal hf (Test.half_gate i)
  obtain ⟨L,M,hl,hm,_,hgap⟩ := hRates hf i
  have hu (k : ℕ) : 0 ≤ rooted f k :=
    div_nonneg (tsum_nonneg fun t : Tree (Fin k) => (t.integral_range hf).1) (by positivity)
  exact coefficient_bound hu ha (h₀.trans (half_ratio hf i)) hr hl hm hgap n

end
end MayerRatios.Compare
