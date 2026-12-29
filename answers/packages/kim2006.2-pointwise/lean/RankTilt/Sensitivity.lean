module

public import RankTilt.Correlation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} {m D : ℕ} {H : V → Finset V} {a b : ℝ}
variable {U : Finset V} {σ : Equiv.Perm V}

private theorem invariant_outside (hs : ∀ i, i ∉ U → σ i = i)
    (H : V → Finset V) (i : V) (t : ℕ) (π : Fin m ≃ V) :
    outsideSum H U i t (relabel m σ π) = outsideSum H U i t π := by
  refine sum_congr rfl (fun j hj => ?_)
  rw [centredSite,centredSite,present_relabel,hs j (mem_sdiff.mp hj).2]

private theorem invariant_price (hs : ∀ i, i ∉ U → σ i = i)
    (H : V → Finset V) (t : ℕ) (π : Fin m ≃ V) :
    priceAt H U t (relabel m σ π) = priceAt H U t π := by
  simp only [priceAt,invariant_outside hs]

private theorem row_center (h : pairModel D H) (π : Fin m ≃ V) {t : ℕ}
    (ht : t ∈ Ioc 0 m) (i : V) (hi : i ∈ U) :
    |(∑ j ∈ H i, present π t j) - D*((t:ℝ)/m)| ≤ priceAt H U t π := by
  have hp : 0 < m := (mem_Ioc.mp ht).1.trans_le (mem_Ioc.mp ht).2
  have hx : (∑ j ∈ H i, present π t j) - D*((t:ℝ)/m) = ∑ j ∈ H i, centredSite π t j := by
    simp only [centredSite,sum_sub_distrib,sum_const,nsmul_eq_mul,h.1 i]
  rw [hx,← sum_inter_add_sum_sdiff (H i) U]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (single_le_sum (f:=fun v => |outsideSum H U v t π|)
    (fun _ _ => abs_nonneg _) hi)
  apply (sum_abs_bound _ (fun j _ => centred_le π (mem_Ioc.mp ht).2 hp j)).trans
  rw [mul_one]
  exact Nat.cast_le.mpr (card_le_card inter_subset_right)

variable [Fintype V]

/-- A centred bound for the change of the pair exponent is invariant on the moved labels. -/
theorem pairSensitivity {V : Type} [Fintype V] {m D : ℕ} {H : V → Finset V}
    {a : ℝ} (h : pairModel D H) (ha : 0 ≤ a) (U : Finset V) (σ : Equiv.Perm V)
    (hs : ∀ i, i ∉ U → σ i = i) (π : Fin m ≃ V) :
    oscillation H a U (relabel m σ π) = oscillation H a U π ∧
    |pairExponent m H a (relabel m σ π) - pairExponent m H a π| ≤
      oscillation H a U π := by
  constructor
  · simp only [oscillation,inside_sum hs,invariant_price hs]
  · apply (exponent_change H ha _ _).trans
    rw [oscillation,mul_comm 2 a,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha
    rw [mul_sum]
    refine sum_le_sum (fun t ht => ?_)
    have hj (i : V) (hi : i ∈ U) :
        |(∑ j ∈ H i, present π t (σ j)) + (∑ j ∈ H i, present π t j) - 2*(D*((t:ℝ)/m))| ≤
          2 * priceAt H U t π := by
      have hx := row_center h (relabel m σ π) ht i hi
      simp only [present_relabel,invariant_price hs] at hx
      rw [two_mul,add_sub_add_comm,two_mul]
      exact (abs_add_le _ _).trans (add_le_add hx (row_center h π ht i hi))
    exact (div_le_div_of_nonneg_right (livePairs_change h hs π t _ _ hj)
      (Nat.cast_nonneg (α:=ℝ) _)).trans_eq (by ring)

variable [Nonempty (Fin m ≃ V)]

theorem pairNoise_nonneg (m D : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ pairNoise m D a := by
  unfold pairNoise
  positivity

theorem pairVariance_nonneg (m D : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ pairVariance m D a := by
  unfold pairVariance
  have := pairNoise_nonneg m D ha
  positivity

private theorem outside_second (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 5)
    {g : (Fin m ≃ V) → ℝ} (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π)
    (i : V) {t : ℕ} (ht : t ∈ Ioc 0 m) :
    let F := pairExponent m H a
    mean F b (fun π => g π * outsideSum H U i t π ^ 2) ≤
      (D + 2000*(D:ℝ)^2*pairNoise m D a) * mean F b g := by
  let T := H i \ U
  let F := pairExponent m H a
  let C := 2000 * pairNoise m D a * mean F b g
  have hm : 0 < m := (mem_Ioc.mp ht).1.trans_le (mem_Ioc.mp ht).2
  have ht' := (mem_Ioc.mp ht).2
  have hc : (T.card:ℝ) ≤ D := Nat.cast_le.mpr ((card_le_card sdiff_subset).trans_eq (h.1 i))
  have hp' : 0 ≤ mean F b g := mean_nonneg hp
  have hn : 0 ≤ C := by unfold C; have := pairNoise_nonneg m D hr.2.2.1; positivity
  have he (j) (hj : j ∈ T) (k) (hk : k ∈ T) :
      mean F b (fun π => g π * (centredSite π t j * centredSite π t k)) ≤
        C + if j = k then mean F b g else 0 := by
    by_cases he : j = k
    · subst k
      rw [ite_eq_left rfl]
      apply le_trans _ (le_add_of_nonneg_left hn)
      refine mean_mono _ _ (fun π => ?_)
      exact mul_le_of_le_one_right (hp π) (by nlinarith [(abs_le.mp (centred_le π ht' hm j))])
    rw [ite_eq_right he,add_zero]
    exact (le_abs_self _).trans (pairCorrelation h hr hb U hu g hg hp t ht' j k
      (mem_sdiff.mp hj).2 (mem_sdiff.mp hk).2 he)
  have hx (π : Fin m ≃ V) : g π * outsideSum H U i t π ^ 2 =
      ∑ j ∈ T, ∑ k ∈ T, g π * (centredSite π t j * centredSite π t k) := by
    simp only [outsideSum,T,sq,← mul_sum,← sum_mul]
  simp only [hx,mean_sum]
  apply (sum_le_sum (fun j hj => sum_le_sum (fun k hk => he j hj k hk))).trans
  calc
    _ = T.card * (T.card * C + mean F b g) := by
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl (fun j hj => ?_)
      simp [sum_add_distrib,hj]
    _ ≤ D * (D * C + mean F b g) := by gcongr
    _ = _ := by unfold C F; ring


private theorem price_second (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : U.card ≤ 5)
    {g : (Fin m ≃ V) → ℝ} (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π)
    {t : ℕ} (ht : t ∈ Ioc 0 m) :
    let F := pairExponent m H a
    mean F b (fun π => g π * priceAt H U t π ^ 2) ≤
      150000*D*(1+D*pairNoise m D a) * mean F b g := by
  let F := pairExponent m H a
  let C := D + 2000*(D:ℝ)^2*pairNoise m D a
  have hD : (1:ℝ) ≤ D := Nat.one_le_cast.mpr hr.2.1
  have hu' : (U.card:ℝ) ≤ 5 := by exact_mod_cast hu
  have hn := pairNoise_nonneg m D hr.2.2.1
  have hc : 0 ≤ C := by unfold C; positivity
  have hg' : 0 ≤ mean F b g := mean_nonneg hp
  apply le_trans (b := mean F b (fun π =>
    50 * g π + 10 * ∑ i ∈ U, g π * outsideSum H U i t π ^ 2))
  · refine mean_mono _ _ (fun π => ?_)
    rw [← mul_sum,mul_comm 50,mul_left_comm 10,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp π)
    let T := fun i => |outsideSum H U i t π|
    have hh := (sum_square_card U T).trans (mul_le_mul_of_nonneg_right hu'
      (show 0 ≤ ∑ i ∈ U, T i ^ 2 by positivity))
    have hs := sq_nonneg ((U.card:ℝ)-∑ i ∈ U, T i)
    simp only [T,sq_abs] at hh hs
    unfold priceAt
    nlinarith [Nat.cast_nonneg (α:=ℝ) U.card]
  · rw [mean_add,mean_scale,mean_scale,mean_sum]
    have hs := sum_le_card_nsmul U
      (fun i => mean F b (fun π => g π * outsideSum H U i t π ^ 2))
      (C * mean F b g) (fun i _ => outside_second h hr hb hu hg hp i ht)
    rw [nsmul_eq_mul] at hs
    have he := hs.trans (mul_le_mul_of_nonneg_right hu' (mul_nonneg hc hg'))
    have hx : 50 + 50*C ≤ 150000*D*(1+D*pairNoise m D a) := by
      unfold C
      nlinarith [mul_nonneg (sq_nonneg (D:ℝ)) hn]
    change 50 * mean F b g + 10 * _ ≤ _ * mean F b g
    linarith [mul_le_mul_of_nonneg_right hx hg']

theorem weighted_cauchy {I : Type} (S : Finset I) (w y : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ S, w i * y i)^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * y i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * y i)
  simpa only [← mul_assoc,mul_pow,← sq,Real.sq_sqrt (hw _)] using h


/-- The conditional second moment of the invariant oscillation is on the pair variance scale. -/
theorem pairSensitivityMoment {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 5)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π) :
    let F := pairExponent m H a
    mean F b (fun π => g π * oscillation H a U π ^ 2) ≤
      3000000 * pairVariance m D a *
        mean F b (fun π => g π * ∑ i ∈ U, rankCost π i ^ 2) := by
  let F := pairExponent m H a
  let L := fun π : Fin m ≃ V => ∑ i ∈ U, rankCost π i
  let M := fun t (π : Fin m ≃ V) => (∑ i ∈ U, present π t i) / t
  let Z := fun t π => g π * L π * M t π
  let C := 150000*D*(1+D*pairNoise m D a)
  have hL (π) : 0 ≤ L π := sum_nonneg (fun _ _ => cost_nonneg π _)
  have hM (t : ℕ) (π) : 0 ≤ M t π :=
    div_nonneg (sum_nonneg (fun _ _ => present_nonneg _ _ _)) (by positivity)
  have hm (π) : (∑ t ∈ Ioc 0 m, M t π) = L π := by
    unfold M L
    simp only [div_eq_mul_inv,sum_mul]
    rw [sum_comm]
    simp only [← div_eq_mul_inv, rank_cost_sum]
  have hz (t : ℕ) : rankSupport U (Z t) := by
    intro π ρ h'
    have he : L π = L ρ := by
      exact sum_congr rfl (fun i hi => by rw [rankCost,rankCost,h' i hi])
    have ht : M t π = M t ρ := by
      unfold M
      rw [sum_congr rfl (fun i hi => show present π t i = present ρ t i by
        rw [present,present,h' i hi])]
    unfold Z
    rw [he,ht,hg π ρ h']
  have hZ (t : ℕ) (π) : 0 ≤ Z t π := mul_nonneg (mul_nonneg (hp π) (hL π)) (hM t π)
  have he (π) : (∑ t ∈ Ioc 0 m, Z t π) = g π * L π ^ 2 := by
    unfold Z
    rw [← mul_sum,hm,mul_assoc,sq]
  have hn := pairNoise_nonneg m D hr.2.2.1
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ (2*a)^2 * mean F b (fun π => ∑ t ∈ Ioc 0 m, Z t π * priceAt H U t π ^ 2) := by
      rw [← mean_scale]
      refine mean_mono F b (fun π => ?_)
      have hw := weighted_cauchy (Ioc 0 m) (fun t => M t π) (fun t => priceAt H U t π)
        (fun t => hM t π)
      rw [hm] at hw
      change g π * (2*a * ∑ t ∈ Ioc 0 m, M t π * priceAt H U t π)^2 ≤ _
      rw [mul_pow,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (mul_le_mul_of_nonneg_left hw (hp π)).trans_eq
      simp only [Z,mul_assoc,mul_sum]
    _ ≤ (2*a)^2 * (C * mean F b (fun π => g π * L π ^ 2)) := by
      rw [mean_sum,show (fun π => g π * L π ^ 2) = (fun π => ∑ t ∈ Ioc 0 m, Z t π)
        from (funext he).symm,mean_sum,mul_sum (Ioc 0 m) _ C]
      exact mul_le_mul_of_nonneg_left (sum_le_sum
        (fun t ht => price_second h hr hb hu (hz t) (hZ t) ht)) (sq_nonneg _)
    _ ≤ (2*a)^2 * (C * (5 * mean F b (fun π => g π * ∑ i ∈ U, rankCost π i ^ 2))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hc
      rw [← mean_scale]
      refine mean_mono F b (fun π => ?_)
      rw [mul_left_comm 5]
      have hu' : (U.card:ℝ) ≤ 5 := by exact_mod_cast hu
      exact mul_le_mul_of_nonneg_left ((sum_square_card U (rankCost π)).trans
        (mul_le_mul_of_nonneg_right hu' (by positivity))) (hp π)
    _ = _ := by unfold C F pairVariance; ring


end RankTilt
