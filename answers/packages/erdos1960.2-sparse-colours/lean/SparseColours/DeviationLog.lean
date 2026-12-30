module

public import SparseColours.DeviationUpper

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Deviation

open SparseColours.Occ
open Real (exp)

variable {V : Type} [Fintype V] {n m u q k d : ℕ}

open Topology
open Real (log)

private lemma log_low {p a c : ℝ} (h : p ≤ (c*a)^u)
    (hp : 0 < p) (ha : 0 < a) (ha' : a < 1) (hc : 0 < c) (hu : 0 < u) :
    1 + log c / log a ≤ log p / (u * log a) := by
  have hl := Real.log_neg ha ha'
  have hu' : 0 < (u:ℝ) := by positivity
  rw [le_div_iff_of_neg (mul_neg_of_pos_of_neg hu' hl)]
  have h₀ := Real.log_le_log hp h
  rw [Real.log_pow,Real.log_mul hc.ne' ha.ne'] at h₀
  refine h₀.trans_eq ?_
  field_simp [hl.ne]
  ring

private lemma log_high {p a c d : ℝ} (h : (c*a^d)^u ≤ p)
    (ha : 0 < a) (ha' : a < 1) (hc : 0 < c) (hu : 0 < u) :
    log p / (u * log a) ≤ d + log c / log a := by
  have hl := Real.log_neg ha ha'
  have hu' : 0 < (u:ℝ) := by positivity
  rw [div_le_iff_of_neg (mul_neg_of_pos_of_neg hu' hl)]
  have h₀ := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_mul hc.ne' (by positivity),Real.log_rpow ha] at h₀
  refine le_trans (le_of_eq ?_) h₀
  field_simp [hl.ne]
  ring

lemma log_law {A P : ℕ → ℝ} {w : ℕ → ℕ} (hw : ∀ᶠ n : ℕ in atTop, 0 < w n)
    (ha : Tendsto A atTop (𝓝 0)) (ha' : ∀ᶠ n in atTop, 0 < A n)
    (up : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, P n ≤ (C * A n)^(w n))
    (low : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (c * (A n)^(1+ε))^(w n) ≤ P n) :
    Tendsto (fun n => log (P n) / (w n * log (A n))) atTop (𝓝 1) := by
  have hl : Tendsto (fun n => log (A n)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ha,ha'⟩)
  obtain ⟨C,hC,hup⟩ := up
  have hs := ha.eventually_lt_const one_pos
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨c,hc,hc'⟩ := low 1 one_pos
    have h := (hl.const_div_atBot (log C)).eventually_const_lt
      (show b-1 < 0 by linarith only [hb])
    filter_upwards [hup,h,hs,hw,ha',hc'] with n h₁ h₂ h₃ h₄ h₅ h₆
    have hp : 0 < P n := lt_of_lt_of_le (by positivity) h₆
    refine lt_of_lt_of_le ?_ (log_low h₁ hp h₅ h₃ hC h₄)
    linarith only [h₂]
  · intro b hb
    let ε := (b-1)/2
    have he : 0 < ε := by unfold ε; linarith only [hb]
    obtain ⟨c,hc,hc'⟩ := low ε he
    have h := (hl.const_div_atBot (log c)).eventually_lt_const he
    filter_upwards [h,hs,hw,ha',hc'] with n h₂ h₃ h₄ h₅ h₆
    refine lt_of_le_of_lt (log_high h₆ h₅ h₃ hc h₄) ?_
    unfold ε at *
    linarith only [h₂]

private lemma rate_small (hq : 3 ≤ q) (hu : 1 ≤ u) (hn : u ≤ n) :
    earlyRate q n u ≤ (u:ℝ)/n := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : (u:ℝ)/n ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hn)
  have h₂ := pow_le_pow_of_le_one (by positivity : 0 ≤ (u:ℝ)/n) h₁
    (show 1 ≤ q by omega)
  rw [pow_one] at h₂
  unfold earlyRate
  split
  · refine max_le h₂ ?_
    have h₃ : (1:ℝ) ≤ n := by exact_mod_cast (hu.trans hn)
    have h₄ : (1:ℝ) ≤ u := by exact_mod_cast hu
    have h₅ : (n:ℝ) ≤ (n:ℝ)^2*u :=
      (le_self_pow₀ h₃ (by decide : 2 ≠ 0)).trans (le_mul_of_one_le_right (by positivity) h₄)
    exact (one_div_le_one_div_of_le hp h₅).trans (div_le_div_of_nonneg_right h₄ hp.le)
  · exact h₂

lemma rate_zero (hq : 3 ≤ q) {w : ℕ → ℕ} (hw : ∀ᶠ n in atTop, 1 ≤ w n)
    (hs : Tendsto (fun n => (w n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => earlyRate q n (w n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [hw,eventually_ge_atTop 1] with n hn hn'
    exact (rate_pos q hn' hn).le
  · filter_upwards [hw,eventually_ge_atTop 1,hs.eventually_lt_const one_pos]
      with n hn hn' hu
    exact rate_small hq hn (by
      exact_mod_cast (div_lt_one (by positivity : 0 < (n:ℝ))).mp hu |>.le)

private lemma rate_three (hu : 0 < u) (hn : 0 < n) (h : u^4 ≤ n) :
    earlyRate 3 n u = 1/((n:ℝ)^2*u) := by
  rw [earlyRate,ite_eq_left rfl]
  apply max_eq_right
  field_simp
  exact_mod_cast h


lemma rate_alternative (hu : 1 ≤ u) (hn : 0 < n) (U : ℕ) (hU : U^4 ≤ n)
    (h : q = 3 ∨ U ≤ u) :
    (q = 3 ∧ earlyRate q n u = 1/((n:ℝ)^2*u)) ∨
      (U ≤ u ∧ earlyRate q n u = ((u:ℝ)/n)^q) := by
  by_cases he : q = 3
  · subst q
    by_cases h' : U ≤ u
    · unfold earlyRate
      simp only [ite_true]
      rcases le_total (((u:ℝ)/n)^3) (1/((n:ℝ)^2*u)) with h|h
      · exact Or.inl ⟨trivial,max_eq_right h⟩
      · exact Or.inr ⟨h',max_eq_left h⟩
    · have hu' : u ≤ U := by omega
      exact Or.inl ⟨rfl,rate_three hu hn ((Nat.pow_le_pow_left hu' _).trans hU)⟩
  · exact Or.inr ⟨h.resolve_left he,ite_eq_right he⟩

lemma two_lower {U : ℕ} {c C ε : ℝ} [NeZero q] (hu : 1 ≤ u)
    (hn : 1 ≤ n) (hU : U^4 ≤ n) (h : q = 3 ∨ U ≤ u)
    (hc : 0 < c) (hC : 0 < C) (he : 0 < ε)
    (hcl : (c / ((n:ℝ)^2*u))^u ≤ failureProb (Fin n) 3 (u-1) m)
    (hde : U ≤ u → (C * ((u:ℝ)/n)^((q:ℝ)+q*ε))^u ≤ failureProb (Fin n) q (u-1) m) :
    (min c C * (earlyRate q n u)^(1+ε))^u ≤ failureProb (Fin n) q (u-1) m := by
  rcases rate_alternative hu hn U hU h with ⟨rfl,h₀⟩|⟨h₁,h₀⟩
  · rw [h₀]
    refine le_trans ?_ hcl
    apply pow_le_pow_left₀ (by positivity)
    have hh : 1/((n:ℝ)^2*u) ≤ 1 := by
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
      exact one_div_le_one_div_of_le one_pos
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn') hu') |>.trans_eq (by norm_num)
    rw [div_eq_mul_one_div c]
    exact mul_le_mul (min_le_left _ _)
      ((Real.rpow_le_rpow_of_exponent_ge (by positivity) hh (by linarith : (1:ℝ) ≤ 1+ε)).trans_eq
        (Real.rpow_one _)) (by positivity) hc.le
  · rw [h₀,← Real.rpow_natCast_mul (by positivity),mul_add,mul_one]
    refine le_trans ?_ (hde h₁)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) _


end SparseColours.Deviation
