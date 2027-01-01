module

public import Pendant.Finite
public import Pendant.Attachment
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Pendant

lemma extension_bound (r : ℕ) (hr : 2 ≤ r) :
    6 + extensionConstant r ≤ 22*((r:ℝ)-1)*r^3 := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h₀ : (1:ℝ) ≤ r := by linarith only [h]
  have h₁ : (1:ℝ) ≤ (r:ℝ)-1 := by linarith only [h]
  have h₂ : (r:ℝ) ≤ (r:ℝ)^3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ h₀)
  have h₃ : ((r:ℝ)-1)*r^2 ≤ (r:ℝ)^3 := by
    rw [pow_succ',mul_comm ((r:ℝ)-1),mul_comm (r:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h₄ := mul_le_mul h₁ (h.trans h₂) (by norm_num) (by linarith only [h₁])
  have h₅ := mul_le_mul_of_nonneg_left h₂ (by linarith only [h₁] : 0 ≤ (r:ℝ)-1)
  have h₆ := mul_le_mul_of_nonneg_left h₃ (by linarith only [h₁] : 0 ≤ (r:ℝ)-1)
  unfold extensionConstant
  linarith only [h₄,h₅,h₆]

private lemma uniform_loss (r : ℕ) (s n ρ : ℝ) (hr : 2 ≤ r)
    (hs : 0 < s) (hn : 0 < n) (hρ : 0 < ρ) (hs' : s ≤ n*ρ^5) (hrρ : r*ρ ≤ 1) :
    n*((r:ℝ)-1+(18+80*r)*ρ+(6+extensionConstant r)*(s/(n*ρ))) ≤
      n*((r:ℝ)-1)*(1+200*ρ) := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : (18+80*r)*ρ ≤ 178*((r:ℝ)-1)*ρ :=
    mul_le_mul_of_nonneg_right (by linarith only [h]) hρ.le
  have h₂ : s/(n*ρ) ≤ ρ^4 := (div_le_iff₀ (mul_pos hn hρ)).mpr (hs'.trans_eq (by ring))
  have h₃ : ((r:ℝ)*ρ)^3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hrρ 3
  have h₄ : (6+extensionConstant r)*(s/(n*ρ)) ≤ 22*((r:ℝ)-1)*ρ := by
    have hp : 0 < (r:ℝ)-1 := by linarith only [h]
    apply le_trans (mul_le_mul (extension_bound r hr) h₂ (by positivity) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left h₃ (mul_pos hp hρ).le]
  rw [mul_assoc n ((r:ℝ)-1)]
  apply mul_le_mul_of_nonneg_left _ hn.le
  linarith only [h₁,h₄]

/-- Uniform comparison for all nontrivial particle counts. See `cor:uniform`. -/
theorem uniformComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ ρ : ℝ) (hr : 2 ≤ r) (hn : r < Fintype.card V)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hs : 1 ≤ s) (hs' : s ≤ Fintype.card V * ρ^5)
    (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (s*γ / (Fintype.card V * ((r:ℝ)-1) * (1+200*ρ))) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hs₀ : 0 < s := by linarith only [hs]
  have hp : 0 < (r:ℝ)-1 := by linarith only [hr']
  by_cases hrρ : (r:ℝ)*ρ ≤ 1
  · have h₀ : (r:ℝ) ≤ Fintype.card V*ρ^4 := by
      apply le_of_mul_le_mul_right _ hρ
      exact (hrρ.trans (hs.trans hs')).trans_eq (by ring)
    have h₁ : 16*r < Fintype.card V := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρ' 4) hn'.le
      exact_mod_cast show 16*(r:ℝ) < Fintype.card V by linarith only [h,h₀,hn']
    have h₂ := hs'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ.le (by linarith only [hρ']) (show 2 ≤ 5 by norm_num)) hn'.le)
    have ht := tunedComparison G r s γ ρ hr h₁ hs₀ h₂ hd hρ hρ' hγ hw
    have hc := extensionConstant_pos r hr
    exact weaken_exclusion (div_le_div_of_nonneg_left (mul_pos hs₀ hγ).le
      (by positivity) (uniform_loss r s _ ρ hr hs₀ hn' hρ hs' hrρ)) ht
  · refine weaken_exclusion ?_ (wideComparison G r s γ (by omega) hn hs₀ hd hγ hw)
    refine le_max_of_le_left (div_le_div_of_nonneg_left (mul_pos hs₀ hγ).le (by positivity) ?_)
    rw [mul_assoc (Fintype.card V:ℝ),mul_comm (r:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hn'.le
    linarith only [lt_of_not_ge hrρ,hρ']

private lemma attachment_degree {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) :
    ∀ i, H.card ≤ (attachment H).degree i := by
  rintro (_|i)
  · exact (extra_degree H).ge
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [clique_degree]
    split
    · rw [sub_add_cancel]
      exact_mod_cast card_le_univ H
    · rename_i hi
      have ht : (H.card:ℝ)+1 ≤ Fintype.card V := by
        exact_mod_cast (card_lt_univ_of_notMem hi)
      linarith only [ht]

lemma attachmentTest (n s r : ℕ) (c t : ℝ) (hs : 1 ≤ s) (hsn : s < n)
    (hr : 2 ≤ r) (hrn : r < n) (ht : 1 ≤ t) (htn : t^2 ≤ (n:ℝ)-1)
    (hv : validFactor n s r c) :
    ∃ H : Finset (Fin (n-1)), H.card = s ∧
      Controls (sliceMass H (r-1)) (sliceEnergy H (r-1)) (c*(t/(t+2))/r) := by
  let V := Fin (n-1)
  have hm : Fintype.card V + 1 = n := by
    unfold V
    rw [Fintype.card_fin]
    omega
  have hm' : (Fintype.card V:ℝ) + 1 = n := by exact_mod_cast hm
  obtain ⟨H,_,hH⟩ := exists_subset_card_eq
    (show s ≤ (univ : Finset V).card by rw [card_univ]; omega)
  have hne : H.Nonempty := card_pos.mp (hH.symm ▸ hs)
  have hsite : Fintype.card (Option V) = n := (Fintype.card_option.trans hm)
  have hdeg : ∀ i, s ≤ (attachment H).degree i := hH ▸ attachment_degree H
  let k := r-1
  have hk : k+1 = r := by unfold k; omega
  have hγ : 0 < t/(t+2) := by positivity
  have hA := attachmentControls H hne k (t/(t+2))
  have hw := hA.2.1.mpr (fastWalk H t ht (htn.trans_eq (by linarith only [hm'])))
  have hg := hv (Option V) (attachment H) hsite hA.1 hdeg _ hγ hw
  have hu := attachmentControls H hne k (c*(t/(t+2))/r)
  have hex := hu.2.2.mp (by rw [hk]; exact hg)
  exact ⟨H,hH,hex⟩

private lemma attachment_bound (n s r : ℕ) (c t : ℝ) (hs : 1 ≤ s) (hsn : s < n)
    (hr : 2 ≤ r) (hrn : r < n) (ht : 1 ≤ t) (htn : t^2 ≤ (n:ℝ)-1)
    (hc : 0 ≤ c) (hv : validFactor n s r c) :
    c*t*((r:ℝ)-1)*((n:ℝ)-2) ≤ s*(t+2)*r := by
  obtain ⟨H,hH,hex⟩ := attachmentTest n s r c t hs hsn hr hrn ht htn hv
  have hm : Fintype.card (Fin (n-1)) + 1 = n := by rw [Fintype.card_fin]; omega
  have hm' : (Fintype.card (Fin (n-1)):ℝ) = n-1 := by
    rw [Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
  have h := slowExclusion H (r-1) (by omega) _ (by positivity) hex
  rw [hH, Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one,hm'] at h
  have htp : 0 < t + 2 := by linarith only [ht]
  have hrp : 0 < (r:ℝ) := by exact_mod_cast show 0 < r by omega
  field_simp at h
  linarith only [h]

private lemma upper (n s r : ℕ) (hs : 1 ≤ s) (hsn : s < n) (hr : 2 ≤ r) (hrn : r < n)
    (c : ℝ) (hv : validFactor n s r c) :
    c ≤ (1+1/((n:ℝ)-2))*(1+2/Real.sqrt ((n:ℝ)-1))*
      (((r:ℝ)/(r-1))*((s:ℝ)/(n-1))) := by
  have hn : (2:ℝ) < n := by exact_mod_cast (hr.trans_lt hrn)
  have hr' : (1:ℝ) < r := by exact_mod_cast show 1 < r by omega
  have hn₁ : (0:ℝ) < n-1 := by linarith only [hn]
  have hn₂ := sub_pos.mpr hn
  have hr₁ := sub_pos.mpr hr'
  have ht := Real.one_le_sqrt.mpr (by linarith only [hn] : (1:ℝ) ≤ n-1)
  rcases le_total c 0 with hc|hc
  · exact hc.trans (by positivity)
  let t := Real.sqrt ((n:ℝ)-1)
  have ht' : 0 < t := Real.sqrt_pos_of_pos hn₁
  have hu := attachment_bound n s r c t hs hsn hr hrn ht (Real.sq_sqrt hn₁.le).le hc hv
  rw [show (1:ℝ)+1/((n:ℝ)-2) = ((n:ℝ)-1)/((n:ℝ)-2) by field_simp; ring]
  change c ≤ _ * (1+2/t)*_
  field_simp
  linarith only [hu]

private lemma valid_lower (n s r : ℕ) (ρ : ℝ) (hs : 1 ≤ s)
    (hr : 2 ≤ r) (hrn : r < n) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16)
    (hs' : (s:ℝ) ≤ n*ρ^5) :
    validFactor n s r ((1-1/(n:ℝ))/(1+200*ρ) * (((r:ℝ)/(r-1))*((s:ℝ)/(n-1)))) := by
  intro V _ _ G hv _ hd γ hγ hw
  have hrn' : r < Fintype.card V := by rwa [hv]
  have ht := uniformComparison G r s γ ρ hr hrn' hρ hρ' (by exact_mod_cast hs)
    (by rwa [hv]) (fun i => by exact_mod_cast hd i) hγ hw
  have hn : (2:ℝ) < n := by exact_mod_cast (hr.trans_lt hrn)
  have hn₁ : (0:ℝ) < n-1 := by linarith only [hn]
  have hrp : 0 < (r:ℝ) := by exact_mod_cast show 0 < r by omega
  have hnp : 0 < (n:ℝ) := by linarith only [hn]
  rw [hv] at ht
  convert ht using 1
  field_simp

private lemma sandwich (n s r : ℕ) (ρ : ℝ) (hb : 1 ≤ s ∧ s < n ∧ 2 ≤ r ∧ r < n)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hs' : (s:ℝ)/n < ρ^5) :
    let L := bestFactor n s r / (((r:ℝ)/(r-1))*((s:ℝ)/(n-1)))
    (1-1/(n:ℝ))/(1+200*ρ) ≤ L ∧
      L ≤ (1+1/((n:ℝ)-2))*(1+2/Real.sqrt ((n:ℝ)-1)) := by
  obtain ⟨hs,hsn,hr,hrn⟩ := hb
  have hn : (2:ℝ) < n := by exact_mod_cast hr.trans_lt hrn
  have hnp : 0 < (n:ℝ) := by linarith only [hn]
  have hs₀ : 0 < (s:ℝ) := by exact_mod_cast hs
  have hr₁ : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast show 1 < r by omega)
  have hn₁ : (0:ℝ) < n-1 := by linarith only [hn]
  have hd : 0 < (((r:ℝ)/(r-1))*((s:ℝ)/(n-1))) := by positivity
  have hs'' : (s:ℝ) ≤ n*ρ^5 := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hnp).mp hs').le
  have hv := valid_lower n s r ρ hs hr hrn hρ hρ' hs''
  dsimp only
  exact ⟨(le_div_iff₀ hd).mpr (le_csSup ⟨_,upper n s r hs hsn hr hrn⟩ hv),
    (div_le_iff₀ hd).mpr (csSup_le ⟨_,hv⟩ (upper n s r hs hsn hr hrn))⟩


/-- The optimal factor, uniformly over particle counts. See `thm:sharp`. -/
theorem sharp (n s r : ℕ → ℕ)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hs : Filter.Tendsto (fun i => (s i:ℝ)/n i) Filter.atTop (nhds 0))
    (hb : ∀ i, 1 ≤ s i ∧ s i < n i ∧ 2 ≤ r i ∧ r i < n i) :
    Filter.Tendsto (fun i => bestFactor (n i) (s i) (r i) /
      (((r i:ℝ)/(r i - 1))*((s i:ℝ)/(n i - 1)))) Filter.atTop (nhds 1) := by
  have ht : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hn
  have hsub (b : ℝ) : Tendsto (fun i => (n i:ℝ)-b) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (a+b))] with i hi
    exact le_sub_iff_add_le.mpr hi
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb'
    let ρ := min (1/16 : ℝ) ((1-b)/400)
    have hρ : 0 < ρ := lt_min (by norm_num) (div_pos (sub_pos.mpr hb') (by norm_num))
    have hρ' : ρ ≤ 1/16 := min_le_left ..
    have hlim : b < (1-0)/(1+200*ρ) := by
      apply (lt_div_iff₀ (by positivity : (0:ℝ) < 1+200*ρ)).mpr
      have h := mul_lt_mul_of_pos_right hb' hρ
      have h' : ρ ≤ (1-b)/400 := min_le_right ..
      linarith only [h,h',hb']
    have hl := ((ht.const_div_atTop 1).const_sub 1).div_const (1+200*ρ)
    filter_upwards [hl.eventually_const_lt hlim,hs.eventually_lt_const (pow_pos hρ 5)] with i hi hsi
    exact hi.trans_le (sandwich _ _ _ ρ (hb i) hρ hρ' hsi).1
  · intro b hb'
    have h₁ := ((hsub 2).const_div_atTop 1).const_add 1
    have h₂ := ((Real.tendsto_sqrt_atTop.comp (hsub 1)).const_div_atTop 2).const_add 1
    have hu := (h₁.mul h₂).eventually_lt_const (show (1+0)*(1+0) < b by simpa using hb')
    have hρ : (0:ℝ) < 1/16 := by norm_num
    filter_upwards [hu,hs.eventually_lt_const (pow_pos hρ 5)] with i hi hsi
    exact (sandwich _ _ _ _ (hb i) hρ le_rfl hsi).2.trans_lt hi

end Pendant
