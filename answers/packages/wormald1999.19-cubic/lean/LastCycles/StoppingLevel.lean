module

public import LastCycles.RecordSum

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {d n m l r I y S M g : ℕ} {z : Bins l y}

open Filter Topology

lemma poisson_decay_zero (hd : 1 ≤ d) :
    Tendsto (fun t : ℕ => poisson d t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ => exp (4/5*(t:ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by norm_num)
      tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.const_div_atTop (polyCost d)) (.of_forall fun n => poisson_nonneg _ (by positivity))
    (.of_forall ?_)
  intro t
  rw [le_div_iff₀ (by positivity)]
  simpa only [sub_zero,poisson_one hd,mul_one] using ratio_mass hd le_rfl (Nat.cast_nonneg t)

lemma eventual_mass (hd : 1 ≤ d) (n : ℕ) (hI : 0 < I) :
    ∀ᶠ t : ℕ in atTop, n * poisson d t ≤ 40*(I:ℝ) := by
  have h := (poisson_decay_zero hd).const_mul (n:ℝ)
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds (by positivity))

lemma level_exists (hd : 1 ≤ d) (hI : 0 < I)
    (hn : 40*(I:ℝ) < n * poisson d M) :
    ∃ y : ℕ, M ≤ y ∧ 40*(I:ℝ) < n * poisson d y ∧
      n * poisson d ((y:ℝ)+1) ≤ 40*(I:ℝ) := by
  have h := (eventual_mass hd n hI).exists
  have h₁ : M < Nat.find h := by
    apply lt_of_not_ge
    intro hm
    exact hn.not_ge ((mul_le_mul_of_nonneg_left (poisson_antitone d
      (Nat.cast_nonneg _) (Nat.cast_le.mpr hm)) (Nat.cast_nonneg n)).trans (Nat.find_spec h))
  refine ⟨Nat.find h - 1,by omega,lt_of_not_ge (Nat.find_min h (by omega)),?_⟩
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  exact Nat.find_spec h

lemma powerTail_zero (hl : 0 < l) : Tendsto (powerTail l) atTop (𝓝 0) := by
  have hh : Tendsto (fun y : ℕ => 1+(y:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      tendsto_natCast_atTop_atTop
  exact ((tendsto_pow_atTop hl.ne').comp hh).const_div_atTop 1

lemma fits_eventually (hl : 0 < l) (I S : ℕ) :
    ∀ᶠ y in atTop, fitsScale l I y S := by
  have hh := (powerTail_zero hl).const_mul ((1+(I:ℝ))^l)
  rw [mul_zero] at hh
  exact (eventually_ge_atTop S).and (hh.eventually (ge_mem_nhds (powerTail_pos (l-1) S)))

lemma good_parameters (hd : 1 ≤ d) (hl : 0 < l) (hI : 0 < I) (S : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ y t : ℕ, t+I = d*n/2 ∧
      40*(I:ℝ) < n * poisson d y ∧ n * poisson d ((y:ℝ)+1) ≤ 40*(I:ℝ) ∧
      fitsScale l I y S := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (fits_eventually hl I S)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*poisson d M) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (poisson_pos hd (Nat.cast_nonneg M))
  filter_upwards [ht.eventually_gt_atTop (40*I),eventually_ge_atTop (2*I)] with n hn hm
  obtain ⟨y,hy,h₁,h₂⟩ := level_exists hd hI hn
  refine ⟨by omega,y,d*n/2-I,?_,h₁,h₂,hM y hy⟩
  have := Nat.le_mul_of_pos_left n hd
  omega

lemma threshold_exists (hd : 1 ≤ d) (hI : 0 < I) (hn : 40*(I:ℝ) ≤ n) :
    ∃ T : ℝ, 0 ≤ T ∧ n * poisson d T = 40*(I:ℝ) := by
  obtain ⟨t,ht⟩ := (eventual_mass hd n hI).exists
  have h : Continuous (fun x => (n:ℝ)*poisson d x) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun x => (poisson_deriv _ x).continuousAt)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (Nat.cast_nonneg t) h.continuousOn
    (show 40*(I:ℝ) ∈ Set.Icc ((n:ℝ)*poisson d t) ((n:ℝ)*poisson d 0)
      from ⟨ht,by rwa [poisson_one hd,mul_one]⟩)
  exact ⟨x,hx.1,he⟩

end LastCycles
