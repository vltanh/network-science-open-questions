module

public import RamseyScan.Finite
public import RamseyScan.Avoid
public import RamseyScan.Geometry
public import RamseyScan.Moments

public section

namespace RamseyScan

open Filter Real

theorem valid_parameters (a : ℕ) {T Q : ℝ} (ht : 0 < T) (hq : 0 < Q) :
    ∀ᶠ k : ℕ in atTop, 0 < bias a k ∧ bias a k < 1 ∧
       0 < T / pairCount k ∧ 0 < Q*k / pairCount k ∧
       T / pairCount k + Q*k / pairCount k < 1 := by
  have tc : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [tc.eventually (eventually_gt_atTop 1),
    tc.eventually (eventually_gt_atTop (2*(T+Q)+1)),
    tc.eventually (eventually_gt_atTop ((a:ℝ)/2*Real.log 2+a))]
    with k hk hlarge ha
  let K := (k:ℝ)+a/2
  have hk' : 0 < (k:ℝ) := by linarith
  have hK : 1 < K := by dsimp [K]; linarith [show 0 ≤ (a:ℝ) by positivity]
  have hK' : 0 < K := by linarith
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : T + Q*k < pairCount k := by
    unfold pairCount
    nlinarith
  have pc : 0 < pairCount k := lt_trans (by positivity) hc
  refine ⟨?_,?_,by positivity,by positivity,?_⟩
  · unfold bias
    positivity
  · have h₁ : (a:ℝ) / K ≤ a := div_le_self (by positivity) hK.le
    have h₂ : (a/2*Real.log 2 + a/K) / (K+1) < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      dsimp [K] at *
      linarith [show 0 ≤ (a:ℝ) by positivity]
    change (1+(a/2*Real.log 2 + a/K)/(K+1))/2 < 1
    linarith
  · rwa [← add_div,div_lt_iff₀ pc,one_mul]

theorem lower_bound (a : ℕ) (C D σ : ℝ)
    (hd : 0 < D) (hs : 0 < σ) (hen : Enumeration a C D σ) :
    ∀ᶠ k : ℕ in atTop, Avoids (size a k C) k a := by
  let Q := 6/σ
  have hq : 0 < Q := by dsimp [Q]; positivity
  have hq' : 2 < σ*Q/2 := by dsimp [Q]; field_simp; linarith
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨H,hh'⟩ := exists_nat_gt ((2+3*Q) / Real.log 2)
  have hp : 0 < H := by
    exact_mod_cast lt_trans (by positivity : (0:ℝ)<(2+3*Q)/Real.log 2) hh'
  have hh := (div_lt_iff₀ lp).mp hh'
  obtain ⟨ξ,hx,hw⟩ := hen Q H hq hq' hh
  obtain ⟨T,ht,hdec⟩ := root_decay D σ ξ Q H hd hs hx hq hq' hh
  obtain ⟨L₀,L,A,B,δ,-,-,hdelt,henum⟩ := hw T ht
  have hlim := hdelt.add (hdec.const_mul B)
  rw [mul_zero,add_zero] at hlim
  filter_upwards [henum,valid_parameters a ht hq,eventually_ge_atTop 2,
    hlim.eventually_lt_const (show (0:ℝ) < 1 by norm_num)]
    with k hbound hpar hk hsmall
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hpar
  apply finite_bound _ _ _ (H*k) L₀ L ⌈A*k/Real.log k⌉₊ _ _ _
    (hk.trans (Nat.le_mul_of_pos_left _ hp)) h₁ h₂ h₃ h₄ h₅
  rw [mul_assoc B] at hbound
  exact hbound.trans_lt hsmall

theorem diverges (a : ℕ) (R : ℕ → ℕ) (hR : ∀ k, ¬ Avoids (R k) k a)
    (hen : ∀ C : ℝ, ∃ D > (0:ℝ), ∃ σ > (0:ℝ), Enumeration a C D σ) :
    Tendsto (fun k : ℕ => exp 1 * R k / (Real.sqrt 2 * (2:ℝ)^(((k:ℝ)+a/2)/2)) -
      k - Real.log k/2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  obtain ⟨D,hd,σ,hs,he⟩ := hen C
  filter_upwards [lower_bound a C D σ hd hs he] with k hk
  let z := (2:ℝ)^(((k:ℝ)+a/2)/2)
  have hlt : Real.sqrt 2 / exp 1 * z * ((k:ℝ)+Real.log k/2+C) < R k := by
    by_contra! h
    exact hR k (hk.restrict (Nat.le_floor h))
  have hz : 0 < z := by dsimp [z]; positivity
  have hnorm : (k:ℝ)+Real.log k/2+C < exp 1 * R k / (Real.sqrt 2*z) := by
    rw [lt_div_iff₀ (by positivity)]
    have h := mul_lt_mul_of_pos_left hlt (exp_pos 1)
    field_simp at h
    linarith
  change C ≤ exp 1 * R k / (Real.sqrt 2*z) - k - Real.log k/2
  linarith

end RamseyScan
