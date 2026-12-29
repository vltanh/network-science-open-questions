module

public import LateClique.HistoryComparison
public import LateClique.RankAsymptotic
public import LateClique.ComponentLaw

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {m k d t j : ℕ} {E U : EdgeSet k} {R : Finset (Fin m)}
  {G : Graph (Fin k ⊕ Fin m)} {I : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m} {g : Schedule k → EdgeHistory (Fin m) → ℝ}

variable {M i : ℕ} {ε x : ℝ}

open Filter Topology

def scaledMarked (d : ℕ) (E : EdgeSet k) (m : ℕ) :=
  costScale d m ^ k * process (V:=Fin k ⊕ Fin m) d (realizes d E)

lemma history_cost_limit (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    Tendsto (scaledMarked d E) (evenOrders d)
      (𝓝 (((d-1).factorial:ℝ)^k * normalizer E)) ∧
    ∀ ε : ℝ, Tendsto (fun m => historyFactor d E (cutoffIndex m) ε) atTop
      (𝓝 (exp (-(k:ℝ)*ε) * (((d-1).factorial:ℝ)^k * normalizer E))) := by
  obtain ⟨L,_,ht,hp⟩ := prescribedLaw hk hd E he
  have ha : Tendsto (fun j : ℕ => ((2*j:ℕ):ℝ)^k * tailProb E E j)
      atTop (𝓝 (normalizer E)) := by
    rw [normalizer_agrees hk hd he ht]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_assoc] using ht.const_mul (2^k)
  constructor
  · have h := hp.div (((translate_cost d k).pow k).mono_left (evenOrders_le d))
      (pow_ne_zero k one_ne_zero)
    rw [one_pow,div_one,mul_pow,mul_comm (2^k:ℝ),mul_assoc,
      ← normalizer_agrees hk hd he ht] at h
    apply h.congr'
    filter_upwards [(eventually_gt_atTop (1:ℕ)).filter_mono (evenOrders_le d)] with m hm
    have hn := costScale_pos d hm
    have hk' := costScale_pos d (by omega : 1 < m+k)
    rw [Pi.div_apply,scaledMarked,div_pow]
    field_simp
  intro ε
  have hw := weighted_limit d k (a:=tailProb E E) ha
  simpa only [historyFactor,neg_zero,Real.exp_zero,one_mul] using
    (((stage_limit d k).neg.rexp.mul_const (exp (-(k:ℝ)*ε))).mul hw)

lemma history_mass_pos (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    ∀ᶠ m in evenOrders d, 0 < scaledMarked d E m := by
  have hp := normalizer_pos hk hd he
  have hf := Nat.factorial_pos (d-1)
  exact (history_cost_limit hk hd he).1.eventually_const_lt (by positivity)

lemma marked_eventually_pos (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    ∀ᶠ m in evenOrders d, 0 < process (V:=Fin k ⊕ Fin m) d (realizes d E) := by
  filter_upwards [history_mass_pos hk hd he] with m hm
  exact pos_of_mul_pos_right hm (pow_nonneg (by
    unfold costScale
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_natCast_nonneg _) _)) _)

lemma history_error_limit (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (hε : 0 < ε) :
    Tendsto (fun m => historyError d E m (cutoffIndex m) ε) atTop (𝓝 0) := by
  simpa only [historyError,missed,Function.comp_apply,sub_self,add_zero] using (((cdf_limit hk hd he).comp cutoff_large).const_sub 1).add
    ((success_limit hd hε).const_sub 1)

lemma independent_range (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E)
    (hf : ∀ σ z, 0 ≤ g σ z ∧ g σ z ≤ 1) :
    0 ≤ independentMean d E g ∧ independentMean d E g ≤ 1 :=
  history_bounds _ _ _ (f:=productTest E g) (fun _ z =>
    lawMean_range hk hd he (f:=fun σ => g σ z) (fun σ => hf σ z))

lemma scaled_test_lower {B x P a b e y : ℝ} (hx : 0 < x) (hp : 0 < P)
    (hb : b = x * P) (ha : a / b ≤ 1) (hy : y ≤ 1) {u : ℝ}
    (h : a * (y-e) ≤ x * u) (ht : B < a / b - 1 - a / b * e) : B < u / P - y := by
  have hb' : 0 < b := hb.symm ▸ mul_pos hx hp
  have hu : a / b * (y-e) ≤ u / P := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hb' hp,hb,← mul_assoc,mul_comm u x,mul_assoc x u]
    exact (mul_le_mul_of_nonneg_right h hp.le).trans_eq (by ring)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hy)]

lemma history_lower (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E)
    (f : ∀ m, Schedule k → EdgeHistory (Fin m) → ℝ)
    (hf : ∀ m σ z, 0 ≤ f m σ z ∧ f m σ z ≤ 1) (B : ℝ) (hB : B < 0) :
    ∀ᶠ m in evenOrders d, B < markedMean d E (f m) /
      process (V := Fin k ⊕ Fin m) d (realizes d E) - independentMean d E (f m) := by
  obtain ⟨ε,hε,hx⟩ := perturb_lower k (show B + 1 < 1 by linarith)
  rw [mul_one] at hx
  obtain ⟨hb,ha⟩ := history_cost_limit hk hd he
  have hp := normalizer_pos hk hd he
  have hfac := Nat.factorial_pos (d-1)
  have hn : 0 < ((d-1).factorial:ℝ)^k * normalizer E := by positivity
  have hr := ((ha ε).mono_left (evenOrders_le d)).div hb hn.ne'
  rw [mul_div_cancel_right₀ _ hn.ne'] at hr
  have hu : exp (-(k:ℝ) * ε) < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) hε)
  have he' := (history_error_limit hk hd he hε).mono_left (evenOrders_le d)
  have hl := (hr.sub_const 1).sub (hr.mul he')
  rw [mul_zero,sub_zero] at hl
  filter_upwards [hl.eventually_const_lt (show B < exp (-(k:ℝ)*ε) - 1 by linarith),
    hr.eventually_lt_const hu,marked_eventually_pos hk hd he,evenOrders_even d,
    (cutoff_window.fit (show 1 ≤ d by omega)).filter_mono (evenOrders_le d),
    (eventually_gt_atTop (1:ℕ)).filter_mono (evenOrders_le d)] with m h1 h2 h3 hm hfit h4
  exact scaled_test_lower (pow_pos (costScale_pos d h4) k) h3 (b:=scaledMarked d E m) rfl
    h2.le (independent_range hk hd he (hf m)).2
    (history_comparison hk hd he hm h4 hfit.1 hfit.2 ε (hf m)) h1

end LateClique
