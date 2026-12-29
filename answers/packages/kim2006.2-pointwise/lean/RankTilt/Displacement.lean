module

public import RankTilt.Replacement

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {I V : Type} {m r D q : ℕ} {R : ℕ → Finset I}
  {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}

  {U : Finset I} {π : I ≃ V} {σ : Equiv.Perm I}

private theorem early (m r q : ℕ) :
    (∑ t ∈ Ioc r m, if t ≤ q then (4:ℝ) else 0) ≤ 4*q := by
  have hsub : (Ioc r m).filter (· ≤ q) ⊆ Ioc 0 q := by
    intro i hi
    obtain ⟨hi,hq⟩ := mem_filter.mp hi
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hi).1, hq⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hq : ((Ioc r m).filter (· ≤ q)).card ≤ q := by
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) (by norm_num)

private theorem high (m r q : ℕ) (hm : 0 < m) :
    (∑ _ ∈ Ioc r m, 160 * (q:ℝ) / m) ≤ 160 * q := by
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m r))
    (by positivity : 0 ≤ 160 * (q:ℝ) / m)).trans_eq ?_
  field_simp

private theorem tail {q : ℕ} (hq : 0 < q) (m r : ℕ) (g : ℕ → ℝ) :
    (∑ t ∈ Ioc r m, if q < t then
      16 * (q:ℝ)^2 * (1/(t:ℝ)^2) + 16 * (g t / (t:ℝ)^2) else 0) ≤
    16 * q + 16 * ∑ t ∈ Ioc (max r q) m, g t / (t:ℝ)^2 := by
  have hf : (Ioc r m).filter (q < ·) = Ioc (max r q) m := by
    ext t
    simp only [mem_filter, mem_Ioc, max_lt_iff]
    tauto
  rw [← sum_filter, hf, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hb : (∑ t ∈ Ioc (max r q) m, 1/(t:ℝ)^2) ≤ 1/(q:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc (le_max_right r q) (le_refl m)) (fun _ _ _ => by positivity)).trans
      (reciprocal_tail hq m)
  refine add_le_add_left ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_) _
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  field_simp

variable [Fintype I]

private theorem blocker_sum (hd : ∀ i ∈ U, σ i ∈ destinations m r R charge U π) :
    (∑ t ∈ Ioc r m, 4 * ∑ i ∈ U, blocker R charge π t (π (σ i))) ≤ 4 * U.card := by
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h := sum_le_sum (s := U) (fun i hi => (destination_spec (hd i hi)).2.2)
  simpa only [blockerWeight, sum_const, nsmul_eq_mul, mul_one] using h

variable [Fintype V]

theorem total_price (h : interactionModel D H Δ charge) (hs : sparse m r D)
    (hr : windows m R) (hm : 0 < m) (hu : U.Nonempty)
    (hl : localized U σ) (hd : ∀ i ∈ U, σ i ∈ destinations m r R charge U π)
    {a : I → V} (ha : ∀ i ∈ U, π i = a i) :
    orderGain m r R Δ π - orderGain m r R Δ (σ.symm.trans π) ≤
      200 * U.card + ∑ i, Real.log (1 + price R H m r U a i (π (σ.symm i))) := by
  let ρ := σ.symm.trans π
  let g := fun t => ∑ e ∈ sites R ρ t, touches H U a e
  let A := fun t => if t ≤ U.card then (4:ℝ) else 0
  let B := fun t => if U.card < t then
    16 * (U.card:ℝ)^2 * (1/(t:ℝ)^2) + 16 * (g t / (t:ℝ)^2) else 0
  let C := fun t => 4 * ∑ i ∈ U, blocker R charge π t (π (σ i))
  have hstep (t : ℕ) (ht : t ∈ Ioc r m) :
      gain (fraction Δ (sites R π t)) - gain (fraction Δ (sites R ρ t)) ≤
        A t + 160 * (U.card : ℝ) / m + B t + C t := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ht
    have hn : 0 ≤ C t := mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => blocker_nonneg h _ _ _ _)
    have hh : 0 ≤ 160 * (U.card : ℝ) / m := by positivity
    rcases le_or_gt t U.card with hq | hq
    · simp only [A, B, ite_eq_left hq, ite_eq_right (not_lt.mpr hq)]
      linarith [(gain_range h (sites R π t)).2, (gain_range h (sites R ρ t)).1]
    · simp only [A, B, ite_eq_right (not_le.mpr hq), ite_eq_left hq]
      rcases le_or_gt t (m/2) with ht' | ht'
      · have hc := low_change h hr hl hd ha (Nat.zero_lt_of_lt h₁) ht'
        unfold g C ρ
        linarith
      · have hgn : 0 ≤ g t := sum_nonneg (fun _ _ => (touches_bounds _ _ _ _).1)
        have hb : 0 ≤ 16 * (U.card:ℝ)^2 * (1/(t:ℝ)^2) + 16 * (g t / (t:ℝ)^2) :=
          by positivity
        have hc := high_change h hs.1 hr π hl h₂ ht'
        exact hc.trans (by linarith)
  have hsum := sum_le_sum hstep
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib] at hsum
  refine hsum.trans ?_
  have hA : ∑ t ∈ Ioc r m, A t ≤ 4 * U.card := early m r U.card
  have hB : ∑ t ∈ Ioc r m, B t ≤ 16 * U.card + 16 * ∑ t ∈ Ioc (max r U.card) m,
      g t / (t:ℝ)^2 := tail (card_pos.mpr hu) m r g
  have hC : ∑ t ∈ Ioc r m, C t ≤ 4 * U.card := blocker_sum hd
  have he : (∑ i, Real.log (1 + price R H m r U a i (π (σ.symm i)))) =
      16 * ∑ t ∈ Ioc (max r U.card) m, g t / (t:ℝ)^2 := price_eval R H m r U a ρ
  rw [he]
  linarith [high m r U.card hm, Nat.cast_nonneg (α := ℝ) U.card]

/-- The deterministic interaction hypotheses supply the small-assignment displacements. -/
theorem displacementEstimate {I V : Type} [Fintype I] [Fintype V] [Nonempty I]
    (m r D : ℕ) (hm : Fintype.card I = m) (R : ℕ → Finset I) (hr : windows m R)
    (H : V → Finset V) (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ)
    (h : interactionModel D H Δ charge) (hs : sparse m r D) :
    displacementCost (orderGain m r R Δ) 200 := by
  constructor
  · intro π
    unfold orderGain
    rw [hm]
    refine ⟨sum_nonneg (fun _ _ => (gain_range h _).1), ?_⟩
    have hb := sum_le_sum (s := Ioc r m) fun t _ => (gain_range h (sites R π t)).2
    rw [sum_const, nsmul_eq_mul, Nat.card_Ioc] at hb
    have hp : ((m-r:ℕ):ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le m r)
    linarith
  intro U hu hq a
  rw [hm] at hq
  have hm' : 0 < m := hm ▸ Fintype.card_pos (α := I)
  refine ⟨destinations m r R charge U, price R H m r U a,
    fun i v => (price_bound R H m r U hu a i v).1, ?_, ?_⟩
  · rw [hm]
    exact price_total hr h hs U hu a
  · intro π hπ
    rw [hm]
    exact ⟨destinations_card hm hr h hs U hq π, destinations_disjoint _ _ _ _ _ _,
      fun _ hl hd => total_price h hs hr hm' hu hl hd hπ⟩

/-- The simultaneous assignment estimate for all retained steps of the order tilt. -/
theorem prescribedRanks {I V : Type} [Fintype I] [Fintype V] [Nonempty I]
    [Nonempty V] [Nonempty (I ≃ V)]
    (m r D : ℕ) (hm : Fintype.card I = m) (R : ℕ → Finset I) (hr : windows m R)
    (H : V → Finset V) (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ)
    (h : interactionModel D H Δ charge) (hs : sparse m r D)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset I) (a : I → V) :
    (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, tilted (orderGain m r R Δ) b π) ≤
      pinFactor 200 m ^ U.card := by
  have hcost := displacementEstimate m r D hm R hr H Δ charge h hs
  have hp := pinBound _ 200 (by norm_num) hcost b hb U a
  rwa [hm] at hp

omit [Fintype I] [Fintype V] in
private theorem live_neighbors (R : ℕ → Finset I) (H : V → Finset V) (π : I ≃ V)
    (t : ℕ) (i : I) :
    (H (π i) ∩ (sites R π t).erase (π i)).card =
      ((R t).erase i |>.filter (fun j => π j ∈ H (π i))).card := by
  let L := ((R t).erase i).filter (fun j => π j ∈ H (π i))
  have he : H (π i) ∩ (sites R π t).erase (π i) = L.map π.toEmbedding := by
    ext v
    simp only [L, mem_inter, mem_erase, mem_map, mem_filter, Equiv.coe_toEmbedding, sites_mem]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨π.symm v, ⟨⟨?_,h₃⟩, by simpa using h₁⟩, by simp⟩
      exact fun h => h₂ (π.symm_apply_eq.mp h)
    · rintro ⟨j, ⟨⟨hj,hj'⟩,he⟩,rfl⟩
      exact ⟨he, (π.injective.ne hj), by simpa⟩
  rw [he, card_map]

omit [Fintype I] in
theorem high_star (hr : windows m R) (h : interactionModel D H Δ charge)
    {t k : ℕ} (ht : t ≤ m) (π : I ≃ V) (hx : 2*(t:ℝ)*k < Δ (sites R π t)) :
    ∃ i ∈ R t, k ≤ ((R t).erase i |>.filter fun j => π j ∈ H (π i)).card := by
  by_contra! hn
  have hb : (∑ e ∈ sites R π t, ((H e ∩ (sites R π t).erase e).card:ℝ)) ≤
      t * (k:ℝ) := by
    conv_lhs => arg 1; rw [sites]
    rw [sum_map]
    refine le_trans ?_ (show (∑ _ ∈ R t, (k:ℝ)) = t * (k:ℝ)
      by rw [sum_const, nsmul_eq_mul, hr.1 _ ht]).le
    exact sum_le_sum (fun i hi => Nat.cast_le.mpr
      ((live_neighbors R H π t i).trans_le (hn i hi).le))
  linarith [(h.2.1 (sites R π t)).2.2.1]

/-- The tilted tail of the forbidden count for the deterministic interaction model. -/
theorem highDeficit {I V : Type} [Fintype I] [Fintype V] [Nonempty I]
    [Nonempty V] [Nonempty (I ≃ V)]
    (m r D : ℕ) (hm : Fintype.card I = m) (R : ℕ → Finset I) (hr : windows m R)
    (H : V → Finset V) (Δ : Finset V → ℝ) (charge : Finset V → V → ℝ)
    (h : interactionModel D H Δ charge) (hs : sparse m r D)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (t k : ℕ) (ht : t ≤ m) :
    (∑ π ∈ univ.filter (fun π : I ≃ V => 2*(t:ℝ)*k < Δ (sites R π t)),
        tilted (orderGain m r R Δ) b π) ≤
      t * (2:ℝ)^t * (m * pinFactor 200 m) * (D * pinFactor 200 m)^k := by
  have hp := prescribedRanks m r D hm R hr H Δ charge h hs b hb
  have hv : Fintype.card V = m :=
    (Fintype.card_congr (Classical.ofNonempty : I ≃ V)).symm.trans hm
  have hb' := starBound (tilted (orderGain m r R Δ) b) (pinFactor 200 m)
    (fun π => (tilted_pos _ _ _).le) (by unfold pinFactor; positivity) hp
    (R t) H D k h.1
  rw [hr.1 t ht, hv] at hb'
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (tilted_pos _ _ _).le)) hb'
  intro π hπ
  simp only [mem_filter, mem_univ, true_and, star] at hπ ⊢
  exact high_star hr h ht π hπ

end RankTilt
