module

public import SparseColours.LateEntropy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

open Real (exp log)
open Filter Topology

lemma divide_tangent {f f' : ℝ → ℝ} {t C : ℝ} (ht : 0 < t)
    (hC : 0 ≤ C) (h : ∀ s, HasDerivAt f (f' s) s) (h0 : f 0 = 0)
    (he : ∀ s : ℝ, 0 < s → s ≤ t → s * f' s - f s ≤ C * s^2) :
    f t - t * f' 0 ≤ C * t^2 := by
  have hs : Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 (f' 0)) := by
    simpa only [show _root_.slope f 0 = fun s => f s / s from
      funext fun y => by rw [slope_def_field,h0,sub_zero,sub_zero]] using
      (h 0).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  let g := fun s => f s / s
  let g' := fun s => (s * f' s - f s) / s^2
  have hg (s : ℝ) (hp : 0 < s) : HasDerivAt g (g' s) s := by
    simpa only [g,g',mul_one,mul_comm (f' s) s] using
      (h s).fun_div (hasDerivAt_id' s) hp.ne'
  have hu : f t / t - C*t ≤ f' 0 := by
    apply ge_of_tendsto hs
    filter_upwards [Ioo_mem_nhdsGT ht] with a ha
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope g g' ha.2 (fun y hy =>
      (hg y (ha.1.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hg y (ha.1.trans hy.1))
    have hzpos := ha.1.trans hz.1
    have h₁ : g' z ≤ C := (div_le_iff₀ (by positivity : 0 < z^2)).mpr
      (he z (ha.1.trans hz.1) hz.2.le)
    have h₂ := (div_le_iff₀ (sub_pos.mpr ha.2)).mp (hz' ▸ h₁ : (g t - g a)/(t-a) ≤ C)
    unfold g at h₂
    linarith only [h₂,mul_nonneg hC ha.1.le]
  have h' := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp hu)
  linarith only [h']

variable {A : Type} [Fintype A] [Nonempty A] (H : A → ℝ)

def moment (t : ℝ) := avg (fun a => exp (t * H a))
def momentSlope (t : ℝ) := avg (fun a => exp (t * H a) * H a)

lemma moment_pos (t : ℝ) : 0 < moment H t :=
  positive_mean (fun _ => Real.exp_pos _)

omit [Nonempty A] in
lemma moment_deriv (t : ℝ) : HasDerivAt (moment H) (momentSlope H t) t := by
  have h (a : A) (_ : a ∈ univ) :
      HasDerivAt (fun s => exp (s * H a)) (exp (t * H a) * H a) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (H a)).exp
  exact (HasDerivAt.fun_sum h).const_mul _

lemma log_deriv (t : ℝ) : HasDerivAt (fun s => log (moment H s))
    (momentSlope H t / moment H t) t :=
  (moment_deriv H t).log (moment_pos _ _).ne'

lemma entropy_deriv (t : ℝ) :
    t * (momentSlope H t / moment H t) - log (moment H t) =
    entropy (fun a => exp (t * H a)) / moment H t := by
  rw [entropy]
  simp only [Real.log_exp,mul_left_comm _ t (H _),mul_avg]
  change _ = (t * momentSlope H t - moment H t * log (moment H t)) / moment H t
  have hp := moment_pos H t
  field_simp



lemma entropy_moment {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (he : ∀ s : ℝ, 0 < s → s ≤ t →
      entropy (fun a => exp (s * H a)) ≤ C * s^2 * moment H s) :
    avg (fun a => exp (t * (H a - avg H))) ≤ exp (C * t^2) := by
  rcases ht.eq_or_lt with h|h
  · simp [← h]
  have hb := divide_tangent h hC (log_deriv H) (by simp [moment]) (fun s hs hs' => by
    rw [entropy_deriv]
    exact (div_le_iff₀ (moment_pos _ _)).mpr (he s hs hs'))
  have h0 : momentSlope H 0 / moment H 0 = avg H := by simp [momentSlope,moment]
  rw [h0] at hb
  have ha (a : A) : exp (t * (H a - avg H)) = exp (t * H a) * exp (-(t * avg H)) := by
    rw [mul_sub,sub_eq_add_neg,Real.exp_add]
  simp only [ha,avg_mul]
  change moment H t * _ ≤ _
  simpa only [Real.exp_sub,Real.exp_log (moment_pos H t),Real.exp_neg,div_eq_mul_inv] using
    Real.exp_monotone hb

theorem late_independent (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      let H : (Fin L → Pair V) → ℝ := total (feasible q r) 0
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        avg (fun ω => Real.exp (t * (H ω - avg H))) ≤ Real.exp (C * L * t^2) := by
  obtain ⟨C,hC,h⟩ := entropy_bound Γ
  refine ⟨C,hC,?_⟩
  intro V _ hn q _ hq r L hL H t ht ht'
  let _ := pair_nonempty hn
  exact entropy_moment H ht (by positivity : 0 ≤ C * L)
    (fun s hs hs' => h hn q hq r L hL s hs.le (hs'.trans ht'))

end SparseColours.Occ
