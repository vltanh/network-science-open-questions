module

public import Pendant.Dense
public import Pendant.AllUpper

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Pendant

private lemma lower_goal (n s r : ℕ) (ρ : ℝ) (hs : 1 ≤ s) (hr : 2 ≤ r) (hrn : r < n)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hn : 64 ≤ n*ρ^11) :
    validFactor n s r ((1-4*ρ)*(1-1/(n:ℝ))/(1+200*ρ) *
      ((r:ℝ)*s/(s+((r:ℝ)-1)*(n-1)))) := by
  intro V _ _ G hv _ hd γ hγ hw
  have hrn' : r < Fintype.card V := by rwa [hv]
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by linarith only [hr']
  have hn' : (2:ℝ) < n := by exact_mod_cast hr.trans_lt hrn
  have hn₀ : (0:ℝ) < n := by linarith only [hn']
  have hn₁ : (0:ℝ) < n-1 := by linarith only [hn']
  have hr₁ : (0:ℝ) < r-1 := by linarith only [hr']
  have hs₀ : (0:ℝ) < s := by exact_mod_cast hs
  have hd' : ∀ i, (s:ℝ) ≤ G.degree i := fun i => by exact_mod_cast hd i
  have hp : 0 < 1-4*ρ := by linarith only [hρ']
  have h₀ : (0:ℝ) < 1-1/(n:ℝ) := by rw [sub_pos,div_lt_iff₀ hn₀]; linarith only [hn']
  have h₁ : (1:ℝ)-1/(n:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have hrw : (1-4*ρ)*(1-1/(n:ℝ))/(1+200*ρ)*((r:ℝ)*s/(s+((r:ℝ)-1)*(n-1)))*γ/r =
      (1-4*ρ)*(1-1/(n:ℝ))/(1+200*ρ)*(s*γ/(s+((r:ℝ)-1)*(n-1))) := by field_simp
  rw [hrw]
  have weaker :
      (1-4*ρ)*(1-1/(n:ℝ))/(1+200*ρ)*(s*γ/(s+((r:ℝ)-1)*(n-1))) ≤
        s*γ/(n*((r:ℝ)-1)*(1+200*ρ)) := by
    calc
      _ ≤ (1-1/(n:ℝ))/(1+200*ρ)*(s*γ/(((r:ℝ)-1)*(n-1))) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact div_le_div_of_nonneg_right (mul_le_of_le_one_left h₀.le
            (by linarith only [hρ])) (by positivity)
        · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_add_of_nonneg_left hs₀.le)
      _ = _ := by field_simp
  by_cases hsmall : (s:ℝ) ≤ n*ρ^5
  · have h := uniformComparison G r s γ ρ hr hrn' hρ hρ' (by exact_mod_cast hs)
      (by rwa [hv]) hd' hγ hw
    rw [hv] at h
    exact weaken_exclusion weaker h
  by_cases hlarge : 1 ≤ (r:ℝ)*ρ
  · have h := wideComparison G r s γ (by omega) hrn' hs₀ hd' hγ hw
    rw [hv] at h
    refine weaken_exclusion (weaker.trans (le_max_of_le_left ?_)) h
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [mul_assoc (n:ℝ),mul_comm (r:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hn₀.le
    linarith only [hlarge,hρ']
  have dense : 64*(r:ℝ)^4 ≤ s*ρ^2 := by
    have h₂ := pow_le_pow_left₀ (by positivity) (le_of_not_ge hlarge) 4
    rw [mul_pow,one_pow] at h₂
    apply le_of_mul_le_mul_right _ (pow_pos hρ 4)
    calc
      _ ≤ 64 := by linarith only [h₂]
      _ ≤ n*ρ^11 := hn
      _ = n*ρ^5*(ρ^2*ρ^4) := by ring
      _ ≤ _ := by
        rw [mul_assoc (s:ℝ)]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) (by positivity)
  have h := denseComparison G r s γ ρ hr hrn' hρ hρ' dense hd' hγ hw
  rw [hv] at h
  refine weaken_exclusion (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right hp.le h₁) (by positivity)).trans ?_
  apply div_le_div_of_nonneg_left hp.le (by positivity)
  linarith only [hρ]

/-- Finite comparison with simultaneous error bounds in the prescribed degree and
particle count. See `thm:all-bounds`. -/
theorem sharpBounds (n s r : ℕ) (ρ : ℝ)
    (hb : 1 ≤ s ∧ s < n ∧ 2 ≤ r ∧ r < n)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hn : 64 ≤ n*ρ^11) :
    let R := bestFactor n s r / ((r:ℝ)*s/(s+((r:ℝ)-1)*(n-1)))
    (1-4*ρ)*(1-1/(n:ℝ))/(1+200*ρ) ≤ R ∧
      R ≤ (1+1/((n:ℝ)-2))^2*(1+2/Real.sqrt ((n:ℝ)-1)) := by
  obtain ⟨hs,hsn,hr,hrn⟩ := hb
  have hn' : (2:ℝ) < n := by exact_mod_cast hr.trans_lt hrn
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast show 0 < r by omega
  have hs₀ : 0 < (s:ℝ) := by exact_mod_cast hs
  have hr₁ : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast show 1 < r by omega)
  have hn₁ : (0:ℝ) < n-1 := by linarith only [hn']
  have hd : 0 < ((r:ℝ)*s/(s+((r:ℝ)-1)*(n-1))) := by positivity
  have hv := lower_goal n s r ρ hs hr hrn hρ hρ' hn
  dsimp only
  exact ⟨(le_div_iff₀ hd).mpr (le_csSup ⟨_,all_upper n s r hs hsn hr hrn⟩ hv),
    (div_le_iff₀ hd).mpr (csSup_le ⟨_,hv⟩ (all_upper n s r hs hsn hr hrn))⟩

/-- The comparison is sharp for every joint sequence of orders, degrees and particle
counts in the nontrivial range. See `thm:all`. -/
theorem sharpAll (n s r : ℕ → ℕ)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hb : ∀ i, 1 ≤ s i ∧ s i < n i ∧ 2 ≤ r i ∧ r i < n i) :
    Filter.Tendsto (fun i => bestFactor (n i) (s i) (r i) /
      ((r i:ℝ)*s i/(s i+((r i:ℝ)-1)*(n i-1)))) Filter.atTop (nhds 1) := by
  have ht : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hn
  have hsub (b : ℝ) : Tendsto (fun i => (n i:ℝ)-b) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (a+b))] with i hi
    exact le_sub_iff_add_le.mpr hi
  have large {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ i in atTop, 64 ≤ (n i:ℝ)*ρ^11 := by
    filter_upwards [ht.eventually (eventually_ge_atTop (64/ρ^11))] with i hi
    exact (div_le_iff₀ (by positivity)).mp hi
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb'
    let ρ := min (1/16 : ℝ) ((1-b)/400)
    have hρ : 0 < ρ := lt_min (by norm_num) (div_pos (sub_pos.mpr hb') (by norm_num))
    have hρ' : ρ ≤ 1/16 := min_le_left ..
    have hlim : b < (1-4*ρ)*(1-0)/(1+200*ρ) := by
      apply (lt_div_iff₀ (by positivity : (0:ℝ) < 1+200*ρ)).mpr
      have h := mul_lt_mul_of_pos_right hb' hρ
      have h' : ρ ≤ (1-b)/400 := min_le_right ..
      linarith only [h,h',hb']
    have hl := (((ht.const_div_atTop 1).const_sub 1).const_mul (1-4*ρ)).div_const (1+200*ρ)
    filter_upwards [hl.eventually_const_lt hlim,large hρ] with i hi hi'
    exact hi.trans_le (sharpBounds _ _ _ ρ (hb i) hρ hρ' hi').1
  · intro b hb'
    have h₁ := ((hsub 2).const_div_atTop 1).const_add 1
    have h₂ := ((Real.tendsto_sqrt_atTop.comp (hsub 1)).const_div_atTop 2).const_add 1
    have hu := ((h₁.pow 2).mul h₂).eventually_lt_const (show (1+0)^2*(1+0) < b by simpa using hb')
    have hρ : (0:ℝ) < 1/16 := by norm_num
    filter_upwards [hu,large hρ] with i hi hi'
    exact (sharpBounds _ _ _ _ (hb i) hρ le_rfl hi').2.trans_lt hi

end Pendant
