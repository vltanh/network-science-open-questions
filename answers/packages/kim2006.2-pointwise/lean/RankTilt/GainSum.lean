module

public import RankTilt.GainControl

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m ℓ D k r h : ℕ}
variable {H J L R : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
variable {z : ℕ → ℝ} {ρ c u E : ℝ}

def timeWeight (m r : ℕ) (u : ℝ) (t : ℕ) : ℝ :=
  ((1-u)/harmonicTail m r) * (1/(t:ℝ))

def rest (m ℓ D r : ℕ) (H L R : V → Finset V) (c u : ℝ) (t : ℕ) (π : Fin m ≃ V) : ℝ :=
  timeScale m r t u * residualCoeff m ℓ D t (u*c) * |pairComponent H t π| +
  timeScale m r t u * 4 * |gated L R t π|

theorem harmonic_pos {m r : ℕ} (hr : r < m) : 0 < harmonicTail m r := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  exact sum_pos' (fun _ _ => by positivity) ⟨m,mem_Ioc.mpr ⟨hr,le_rfl⟩,by positivity⟩

theorem time_weights {m r : ℕ} {u : ℝ} (hr : r < m) (hu : u < 1) :
    (∀ t ∈ Ioc r m, 0 ≤ timeWeight m r u t) ∧
      u + ∑ t ∈ Ioc r m, timeWeight m r u t = 1 := by
  have hh := harmonic_pos hr
  have hu' := sub_pos.mpr hu
  constructor
  · intro t _
    unfold timeWeight
    positivity
  unfold timeWeight
  rw [←mul_sum,show (∑ t ∈ Ioc r m, 1/(t:ℝ)) = harmonicTail m r from rfl,
    div_mul_cancel₀ _ hh.ne']
  ring

private theorem time_weighted (hs : smoothRegime m ℓ D k r h c u E)
    {t : ℕ} (ht : t ∈ Ioc r m) (π : Fin m ≃ V) :
    (residualCoeff m ℓ D t (u*c) * |pairComponent H t π| + 4*|gated L R t π|)/t^2 =
       timeWeight m r u t * rest m ℓ D r H L R c u t π := by
  have hu := sub_pos.mpr hs.mix.2
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp ht).1)
  have hh := harmonic_pos hs.tail
  unfold timeWeight rest timeScale
  field_simp

private theorem early_gain (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    (hs : smoothRegime m ℓ D k r h c u E) {π : Fin m ≃ V}
    (hw : controlled ℓ D h H J π) :
    (∑ t ∈ Ioc k r, gain (fraction Δ (sites (block m) π t))) ≤
      4*((r-k-h:ℕ):ℝ) + (-(u*c)*((ℓ:ℝ)/m)) * ∑ t ∈ Ioc 0 r, pairComponent H t π/t := by
  have hr := hs.tail.le
  rcases hs.early with he|⟨he,hu⟩
  · subst h
    have h₁ (t : ℕ) (ht : t ∈ Ioc k r) : gain (fraction Δ (sites (block m) π t)) = 0 := by
      have ht' : t ∈ Ioc 0 m := Ioc_subset_Ioc (Nat.zero_le _) hr ht
      exact (hd.separated_zero ht' (mem_Ioc.mp ht).2 hw.2.2).1
    rw [sum_eq_zero h₁,Nat.sub_eq_zero_of_le (Nat.sub_le r k)]
    simp only [Nat.cast_zero,mul_zero,zero_add]
    have hn : 0 ≤ u*c*((ℓ:ℝ)/m) := mul_nonneg (mul_nonneg hs.mix.1 hs.tilt.1) (by positivity)
    rw [neg_mul]
    refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn) (sum_nonpos fun t ht => ?_)
    have ht' : t ∈ Ioc 0 m := Ioc_subset_Ioc le_rfl hr ht
    exact div_nonpos_of_nonpos_of_nonneg (hd.separated_zero ht' (mem_Ioc.mp ht).2 hw.2.2).2
      (Nat.cast_nonneg _)
  simp only [hu,zero_mul,neg_zero,add_zero,he,Nat.sub_zero]
  have h₁ (t : ℕ) (ht : t ∈ Ioc k r) : gain (fraction Δ (sites (block m) π t)) ≤ 4 := by
    have ht' : t ∈ Ioc 0 m := Ioc_subset_Ioc (Nat.zero_le _) hr ht
    rw [hd.fraction_eq ht']
    obtain ⟨h₀,h₂⟩ := hd.obstruction_bounds ht' π
    have h₃ := gainTangent 0 (obstructionRatio H L R t π)
    rw [show gain 0 = 0 by norm_num [gain]] at h₃
    nlinarith [gainSlope_le (obstructionRatio H L R t π)]
  refine (sum_le_sum h₁).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_comm]

theorem reference_nonneg (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    {t : ℕ} (ht : t ∈ Ioc 0 m) : 0 ≤ -Real.log (1-z t) := by
  obtain ⟨h₀,h₁,_⟩ := hd.curve _ ht
  exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))

theorem smoothData.sum_upper (hd : smoothData m ℓ D ρ H J L R Δ charge z)
    (hs : smoothRegime m ℓ D k r h c u E) {π : Fin m ≃ V}
    (hw : controlled ℓ D h H J π) :
    orderGain m k (block m) Δ π ≤
      ((∑ t ∈ Ioc 0 m, -Real.log (1-z t)) + 36*ρ*harmonicTail m 0 + 4*((r-k-h:ℕ):ℝ)) +
        u * rawPairs m H (c*((ℓ:ℝ)/m)) π +
        ∑ t ∈ Ioc r m, timeWeight m r u t * rest m ℓ D r H L R c u t π := by
  have he := early_gain hd hs hw
  have hm (t) (ht : t ∈ Ioc r m) := hd.step_upper hs.degree
    (show t ∈ Ioc 0 m from Ioc_subset_Ioc (Nat.zero_le _) le_rfl ht) hs.fraction hw.2.1
  have hw' (t) (ht : t ∈ Ioc r m) := time_weighted (H:=H) (L:=L) (R:=R) hs ht π
  have h₁ := sum_le_sum hm
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_congr rfl hw',←mul_sum] at h₁
  have h₂ : (∑ t ∈ Ioc r m, -Real.log (1-z t)) ≤ ∑ t ∈ Ioc 0 m, -Real.log (1-z t) :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le r) le_rfl)
      (fun _ ht _ => reference_nonneg hd ht)
  have h₃ : (∑ t ∈ Ioc r m, 36*ρ/t) ≤ 36*ρ*harmonicTail m 0 := by
    unfold harmonicTail
    rw [mul_sum]
    simp only [mul_one_div]
    have := hd.positive
    exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le r) le_rfl)
      (fun _ _ _ => by positivity)
  unfold orderGain rawPairs
  rw [←sum_Ioc_consecutive _ hs.start hs.tail.le,
    ←sum_Ioc_consecutive (fun t => pairComponent H t π/t) (Nat.zero_le r) hs.tail.le]
  linear_combination he + h₁ + h₂ + h₃

end RankTilt
