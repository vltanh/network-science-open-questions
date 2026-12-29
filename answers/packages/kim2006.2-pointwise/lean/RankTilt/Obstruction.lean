module

public import RankTilt.LocalDrift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m ℓ t : ℕ} {H L R : V → Finset V}

theorem centred_total (π : Fin m ≃ V) (hm : 0 < m) (ht : t ≤ m) :
    (∑ i, centredSite π t i) = 0 := by
  have hc : Fintype.card V = m := (Fintype.card_congr π.symm).trans (Fintype.card_fin _)
  rw [show (∑ i, centredSite π t i) =
    ∑ i, (present π t i - (t:ℝ)/m) from rfl, sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,hc,present_total π ht,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),sub_self]

theorem centred_rows (h : pairModel (2*ℓ) H) (π : Fin m ≃ V)
    (hm : 0 < m) (ht : t ≤ m) : (∑ u, ∑ i ∈ H u, centredSite π t i) = 0 := by
  have hb := bilinear_symm h (fun _ => 1) (centredSite π t)
  simpa only [bilinear,one_mul,sum_const,h.1,nsmul_eq_mul,mul_one,← sum_mul,
    centred_total π hm ht,zero_mul] using hb

theorem live_pairs_expand (h : pairModel (2*ℓ) H) (π : Fin m ≃ V)
    (hm : 0 < m) (ht : t ≤ m) :
    livePairs H t π = pairComponent H t π + m*ℓ*((t:ℝ)/m)^2 := by
  let p := (t:ℝ)/m
  let Y := centredSite π t
  have hc : Fintype.card V = m := (Fintype.card_congr π.symm).trans (Fintype.card_fin _)
  have hr (u : V) : present π t u * (∑ i ∈ H u, present π t i) =
      (∑ i ∈ H u, Y u * Y i) + p * (∑ i ∈ H u, Y i) +
        (2*ℓ*p)*Y u + 2*ℓ*p^2 := by
    have hy (i : V) : present π t i = Y i + p := by unfold Y centredSite p; ring
    simp only [hy,sum_add_distrib,sum_const,nsmul_eq_mul,h.1,Nat.cast_mul,Nat.cast_ofNat,
      ← mul_sum]
    ring
  unfold livePairs pairComponent
  rw [sum_congr rfl (fun u _ => hr u)]
  unfold Y p
  simp only [sum_add_distrib,← mul_sum,centred_rows h π hm ht,centred_total π hm ht,
    sum_const,nsmul_eq_mul,card_univ,hc]
  ring

theorem obstruction_nonneg (H L R : V → Finset V) (t : ℕ) (π : Fin m ≃ V) :
    0 ≤ obstruction H L R t π := by
  have hp (U : Finset V) : 0 ≤ ∑ v ∈ U, present π t v :=
    sum_nonneg (fun _ _ => present_nonneg _ _ _)
  exact add_nonneg
    (div_nonneg (sum_nonneg (fun _ _ => mul_nonneg (present_nonneg _ _ _) (hp _))) (by norm_num))
    (sum_nonneg (fun u _ => mul_nonneg (mul_nonneg (sub_nonneg.mpr (present_le π t u)) (hp _))
      (hp _)))

omit [Fintype V] in
private theorem blocker_row (h : pairSplit ℓ H L R) (π : Fin m ≃ V) (t : ℕ) (u : V) :
    let p := (t:ℝ)/m
    let Y := centredSite π t
    (1-present π t u) * (∑ i ∈ L u, present π t i) * (∑ j ∈ R u, present π t j) =
      (1-p)*(ℓ:ℝ)^2*p^2 + ((1-p)*ℓ*p) * (∑ i ∈ H u, Y i) -
      ((ℓ:ℝ)^2*p^2) * Y u - (ℓ*p) * (∑ i ∈ H u, Y u * Y i) +
      (1-p) * (∑ i ∈ L u, ∑ j ∈ R u, Y i * Y j) -
      (∑ i ∈ L u, ∑ j ∈ R u, Y i * Y j * Y u) := by
  obtain ⟨hl,hr,hd,hu,_⟩ := h.2 u
  let p := (t:ℝ)/m
  let Y := centredSite π t
  have hy (i : V) : present π t i = Y i + p := by unfold Y centredSite p; ring
  dsimp only
  simp only [hy,sum_add_distrib,sum_const,hl,hr,nsmul_eq_mul,hu,sum_union hd,← sum_mul,
    ← mul_sum]
  unfold Y p
  ring

/-- Expand the forbidden count into adjacent, opposite and triple products for a split interaction graph. -/
theorem obstructionExpansion {V : Type} [Fintype V] {m ℓ t : ℕ} {H L R : V → Finset V}
    (h : pairSplit ℓ H L R) (hm : 0 < m) (ht : t ≤ m) (π : Fin m ≃ V) :
    let p := (t:ℝ)/m
    obstruction H L R t π =
      m*ℓ*p^2 + m*(1-p)*(ℓ:ℝ)^2*p^2 +
        (1-2*ℓ*p)*pairComponent H t π +
        (1-p)*outerComponent L R t π - tripleComponent L R t π := by
  have hc : Fintype.card V = m := (Fintype.card_congr π.symm).trans (Fintype.card_fin _)
  rw [obstruction,live_pairs_expand h.1 π hm ht,sum_congr rfl (fun u _ => blocker_row h π t u)]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hc,
    ← mul_sum,centred_rows h.1 π hm ht,centred_total π hm ht]
  unfold pairComponent outerComponent tripleComponent
  simp only [← mul_sum]
  ring


theorem pairError_nonneg (m D t : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ pairError m D t a := by
  unfold pairError
  have := pairVariance_nonneg m D ha
  have := harmonic_nonneg m 0
  positivity

/-- Sum the error over time without a logarithm in the leading variance term. -/
theorem pairErrorSum (m ℓ : ℕ) :
    (∑ t ∈ Ioc 0 m, pairError m (2*ℓ) t ((ℓ:ℝ)/m)) ≤ pairBudget m ℓ := by
  have hx : (∑ t ∈ Ioc 0 m, harmonicTail m t ^ 2) ≤ 2 * (m:ℝ) := by
    apply le_trans _ (cost_moments m).2
    apply le_trans (b:=∑ t ∈ range (m+1), harmonicTail m t ^ 2)
    · exact sum_le_sum_of_subset_of_nonneg
        (fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp h).2))
        (fun _ _ _ => sq_nonneg _)
    · rw [sum_range_succ]
      simp [harmonicTail]
  have hh : (∑ t ∈ Ioc 0 m, harmonicTail m 0 / t) = harmonicTail m 0 ^ 2 := by
    rw [sq,harmonicTail,mul_sum]
    simp only [mul_one_div]
  have hv := pairVariance_nonneg m (2*ℓ) (show 0 ≤ (ℓ:ℝ)/m by positivity)
  unfold pairBudget pairError
  rw [← mul_sum,sum_add_distrib,hh,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,
    Nat.sub_zero,mul_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add _ le_rfl
  rw [mul_comm _ (pairVariance _ _ _)]
  exact mul_le_mul_of_nonneg_left (by linarith) hv

section Change

variable {Ω : Type} [Fintype Ω]

def offset (F : Ω → ℝ) (b : ℝ) (g : Ω → ℝ) : ℝ := mean F b g - mean F 0 g

theorem offset_add (F : Ω → ℝ) (b : ℝ) (g h : Ω → ℝ) :
    offset F b (fun π => g π + h π) = offset F b g + offset F b h := by
  simp only [offset,mean_add]
  ring

theorem offset_sub (F : Ω → ℝ) (b : ℝ) (g h : Ω → ℝ) :
    offset F b (fun π => g π - h π) = offset F b g - offset F b h := by
  simp only [offset,mean_sub]
  ring

theorem offset_scale (F : Ω → ℝ) (b c : ℝ) (g : Ω → ℝ) :
    offset F b (fun π => c * g π) = c * offset F b g := by
  simp only [offset,mean_scale,mul_sub]

theorem offset_div (F : Ω → ℝ) (b c : ℝ) (g : Ω → ℝ) :
    offset F b (fun π => g π / c) = offset F b g / c := by
  simp only [offset,mean_div,sub_div]

theorem offset_sum {I : Type} (F : Ω → ℝ) (b : ℝ) (S : Finset I) (g : I → Ω → ℝ) :
    offset F b (fun π => ∑ i ∈ S, g i π) = ∑ i ∈ S, offset F b (g i) := by
  simp only [offset,mean_sum,sum_sub_distrib]

theorem offset_const [Nonempty Ω] (F : Ω → ℝ) (b c : ℝ) :
    offset F b (fun _ => c) = 0 := by simp [offset,mean_const]

end Change

end RankTilt
