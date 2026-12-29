module

public import RankTilt.Occupancy

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

private theorem slope_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ gainSlope x ∧ gainSlope x ≤ 1+4*x := by
  have h : 0 < 1 - min x (3/4) := by linarith [min_le_right x (3/4)]
  have h₁ : gainSlope x = 1 + gainSlope x * min x (3/4) := by
    unfold gainSlope
    field_simp
    ring
  have ht : 0 ≤ min x (3/4) := by positivity
  have hg : 0 < gainSlope x := by unfold gainSlope; positivity
  constructor
  · nlinarith
  exact h₁.le.trans (by gcongr; exact gainSlope_le _; exact min_le_left _ _)

private theorem slope_coeff {a q t v K : ℝ} (ht : 1 ≤ t) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hq : q ≤ 1) (hv : 0 ≤ v) (hk : v*t ≤ 2*K) :
    |gainSlope v * (1-2*a*t) / (t*(2*t-1)) + q*a/t| ≤
      (4 + (8*K+(1-q)*t)*a)/t^2 := by
  have ht' : 0 < t := by linarith
  have h₂ : 0 < 2*t-1 := by linarith
  have hs := slope_bounds hv
  have hg := gainSlope_le v
  have hs₀ : 0 ≤ gainSlope v := by linarith
  have h₁ : |gainSlope v * (1-a) / (t*(2*t-1))| ≤ 4/t^2 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hs₀ (sub_nonneg.mpr ha.2)) (by positivity))]
    have h₁ : gainSlope v * (1-a) ≤ 4 := by nlinarith [ha.1]
    exact div_le_div₀ (by norm_num) h₁ (sq_pos_of_pos ht') (by nlinarith)
  have h₃ : |(gainSlope v - q)*a/t| ≤ (8*K+(1-q)*t)*a/t^2 := by
    have hh : 0 ≤ gainSlope v - q := by linarith
    have := ha.1
    rw [abs_of_nonneg (by positivity)]
    have hu : (gainSlope v - q)*t ≤ 8*K+(1-q)*t := by nlinarith
    calc
      _ = (gainSlope v - q)*t*a/t^2 := by field_simp
      _ ≤ _ := by gcongr
  rw [show gainSlope v * (1-2*a*t) / (t*(2*t-1)) + q*a/t =
      gainSlope v * (1-a) / (t*(2*t-1)) - (gainSlope v - q)*a/t by
        field_simp; ring,add_div]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

private theorem scalar_gain {a q t x z ρ v K P O : ℝ}
    (ht : 1 ≤ t) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hq : q ≤ 1) (hv : 0 ≤ v) (hk : v*t ≤ 2*K) (hz : z ≤ 3/4)
    (hx : |x-z| ≤ 9*ρ/t)
    (he : v = x + ((1-2*a*t)*P+O)/(t*(2*t-1))) :
    gain v ≤ -Real.log (1-z) + 36*ρ/t + (-q*a)*(P/t) +
      ((4 + (8*K+(1-q)*t)*a)*|P| + 4*|O|)/t^2 := by
  have ht' : 0 < t := by linarith
  have h₂ : 0 < 2*t-1 := by linarith
  have hs := slope_bounds hv
  have hg := gainSlope_le v
  have hs₀ : 0 ≤ gainSlope v := by linarith
  have h₁ := slope_coeff ht ha hq hv hk
  have h₃ : gainSlope v*(x-z) ≤ 36*ρ/t := by
    rw [show 36*ρ/t=4*(9*ρ/t) by ring]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hs₀).trans
      (mul_le_mul hg hx (abs_nonneg _) (by norm_num))
  have h₄ : gainSlope v/(t*(2*t-1))*O ≤ 4/t^2*|O| := by
    have hh : gainSlope v/(t*(2*t-1)) ≤ 4/t^2 :=
      div_le_div₀ (by norm_num) hg (sq_pos_of_pos ht') (by nlinarith)
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hh (abs_nonneg O))
  have h₅ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg P)
  rw [←abs_mul] at h₅
  have h₆ := (le_abs_self _).trans h₅
  have hg' : gain z = -Real.log (1-z) := by simp [gain,hz]
  have h₇ := gainTangent z v
  rw [hg'] at h₇
  linear_combination h₇ + h₃ + h₄ + h₆ + (gainSlope v)*he

variable {V : Type} [Fintype V] {m ℓ D t : ℕ}
variable {H J L R : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
variable {z : ℕ → ℝ} {ρ q : ℝ}

theorem smoothData.fraction_eq (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    (ht : t ∈ Ioc 0 m) (π : Fin m ≃ V) :
    fraction Δ (sites (block m) π t) = obstructionRatio H L R t π := by
  rw [fraction,sites_card (block_windows _) _ (mem_Ioc.mp ht).2,hd.count _ ht]
  rfl

theorem smoothData.obstruction_bounds (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    (ht : t ∈ Ioc 0 m) (π : Fin m ≃ V) :
    0 ≤ obstructionRatio H L R t π ∧ obstructionRatio H L R t π ≤ 1 := by
  obtain ⟨h₀,h₁,_⟩ := hd.interaction.2.1 (sites (block m) π t)
  rw [sites_card (block_windows _) _ (mem_Ioc.mp ht).2] at h₁
  have ht' : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
  have hp : 0 < (t:ℝ)*(2*t-1) := by nlinarith
  rw [obstructionRatio,←hd.count _ ht]
  exact ⟨div_nonneg h₀ hp.le,(div_le_one hp).mpr h₁⟩

theorem smoothData.load_bound (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    (ht : t ∈ Ioc 0 m) {π : Fin m ≃ V} (hc : capped D J π) :
    obstructionRatio H L R t π*t ≤ 2*loadCap m D t := by
  let S := sites (block m) π t
  have he : S.card = t := sites_card (block_windows _) _ (mem_Ioc.mp ht).2
  have hh (e : V) : ((J e ∩ S.erase e).card:ℝ) ≤ loadCap m D t :=
    (Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset e S)))).trans
      (hc _ ht e)
  have hh' := sum_le_sum (s:=S) fun e _ => hh e
  rw [sum_const,nsmul_eq_mul,he] at hh'
  have h₁ := (hd.interaction.2.1 S).2.2.1.trans (mul_le_mul_of_nonneg_left hh' (by norm_num))
  have ht' : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
  have hp : 0 < (t:ℝ)*(2*t-1) := by nlinarith
  have hn : 0 ≤ loadCap m D t := by
    have hk : 0 ≤ pinFactor 200 m := by unfold pinFactor; positivity
    unfold loadCap
    have : 0 ≤ Real.log (m+1:ℝ) := Real.log_nonneg (by simp)
    positivity
  rw [obstructionRatio,←hd.count _ ht,div_mul_eq_mul_div,div_le_iff₀ hp]
  change Δ S * t ≤ _
  refine (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans ?_
  linear_combination 2*loadCap m D t*t*ht'

theorem smoothData.step_upper (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    (hl : ℓ ≤ m) (ht : t ∈ Ioc 0 m) (hq : q ≤ 1) {π : Fin m ≃ V} (hc : capped D J π) :
    gain (fraction Δ (sites (block m) π t)) ≤ -Real.log (1-z t) + 36*ρ/t +
      (-q*((ℓ:ℝ)/m))*(pairComponent H t π/t) +
      (residualCoeff m ℓ D t q * |pairComponent H t π| + 4*|gated L R t π|)/t^2 := by
  have hm := (mem_Ioc.mp ht).1.trans_le (mem_Ioc.mp ht).2
  have hℓ : (ℓ:ℝ)/m ≤ 1 := (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr hl)
  have ht' : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr (mem_Ioc.mp ht).1
  rw [hd.fraction_eq ht]
  refine scalar_gain ht' ⟨by positivity,hℓ⟩ hq (hd.obstruction_bounds ht π).1
    (hd.load_bound ht hc) (hd.curve _ ht).2.1 (hd.curve _ ht).2.2 ?_
  rw [obstructionRatio,obstructionExpansion hd.pairs hm (mem_Ioc.mp ht).2]
  unfold gated
  ring

theorem smoothData.separated_zero (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    (ht : t ∈ Ioc 0 m) {π : Fin m ≃ V} {h : ℕ} (hh : t ≤ h) (hc : separated h J π) :
    gain (fraction Δ (sites (block m) π t)) = 0 ∧ pairComponent H t π ≤ 0 := by
  let S := sites (block m) π t
  have hs : S ⊆ sites (block m) π h := by
    intro i hi
    exact (sites_mem _ _ _ _).mpr
      ((block_windows m).2 hh ((sites_mem _ _ _ _).mp hi))
  have he (i) (hi : i ∈ S) : J i ∩ S.erase i = ∅ := by
    refine eq_empty_of_forall_notMem fun j hj => ?_
    obtain ⟨hj',hj''⟩ := mem_inter.mp hj
    have hn := mem_erase.mp hj''
    exact hn.1 (hc i (hs hi) j hj' (hs hn.2)).symm
  have hu := (hd.interaction.2.1 S).2.2.1
  rw [sum_congr rfl (fun i hi => congrArg (fun U : Finset V => (U.card:ℝ)) (he i hi))] at hu
  simp only [card_empty,Nat.cast_zero,sum_const_zero,mul_zero] at hu
  have he' : Δ S = 0 := le_antisymm hu (hd.interaction.2.1 S).1
  constructor
  · change gain (fraction Δ S) = _
    norm_num [fraction,he',gain]
  change Δ (sites (block m) π t) ≤ 0 at hu
  rw [hd.count _ ht,obstruction] at hu
  have hp (U : Finset V) : 0 ≤ ∑ v ∈ U, present π t v :=
    sum_nonneg (fun _ _ => present_nonneg _ _ _)
  have h₁ : livePairs H t π ≤ 0 := le_trans (le_add_of_nonneg_right
    (sum_nonneg (fun u _ => mul_nonneg (mul_nonneg (sub_nonneg.mpr (present_le π t u)) (hp _))
      (hp _)))) hu
  rw [live_pairs_expand hd.pairs.1 π ((mem_Ioc.mp ht).1.trans_le (mem_Ioc.mp ht).2)
    (mem_Ioc.mp ht).2] at h₁
  exact le_trans (le_add_of_nonneg_right (by positivity)) h₁

end RankTilt
