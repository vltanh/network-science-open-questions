module

public import RankTilt.Gain
public import RankTilt.Live

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {I V : Type} {m r D q : ℕ} {R : ℕ → Finset I}
  {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}

theorem reciprocal_tail {u : ℕ} (hu : 0 < u) (m : ℕ) :
    ∑ t ∈ Ioc u m, 1/(t:ℝ)^2 ≤ 1/(u:ℝ) := by
  rcases le_total u m with hm | hm
  · suffices ∑ t ∈ Ioc u m, 1/(t:ℝ)^2 ≤ 1/(u:ℝ) - 1/(m:ℝ) from
      this.trans (sub_le_self _ (by positivity))
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn]
      have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (hu.trans_le hn)
      have hs : 1/((n:ℝ)+1)^2 ≤ 1/n - 1/((n:ℝ)+1) := by
        field_simp
        linarith
      push_cast
      linarith
  · rw [Ioc_eq_empty_of_le hm, sum_empty]
    positivity

theorem harmonic_nonneg (m r : ℕ) : 0 ≤ harmonicTail m r :=
  sum_nonneg (fun t _ => by positivity)

theorem sites_card (hr : windows m R) (π : I ≃ V) {t : ℕ} (ht : t ≤ m) :
    (sites R π t).card = t := by rw [sites,card_map,hr.1 t ht]

theorem sites_mem (R : ℕ → Finset I) (π : I ≃ V) (t : ℕ) (e : V) :
    e ∈ sites R π t ↔ π.symm e ∈ R t := by
  simp only [sites, mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa
  · exact fun he => ⟨π.symm e, he, π.apply_symm_apply e⟩

/-- Reciprocal-square time spent live, starting after the assignment size. -/
def liveTime (R : ℕ → Finset I) (m r q : ℕ) (i : I) : ℝ :=
  ∑ t ∈ Ioc (max r q) m, if i ∈ R t then 1 / (t:ℝ)^2 else 0

theorem liveTime_nonneg (R : ℕ → Finset I) (m r q : ℕ) (i : I) :
    0 ≤ liveTime R m r q i :=
  sum_nonneg (fun t _ => by split <;> positivity)

theorem liveTime_bound (R : ℕ → Finset I) (m r : ℕ) (hq : 0 < q) (i : I) :
    liveTime R m r q i ≤ 1 / (q:ℝ) := by
  refine le_trans ?_ (reciprocal_tail hq m)
  rw [liveTime, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg
    ((filter_subset _ _).trans (Ioc_subset_Ioc (le_max_right _ _) le_rfl))
    (fun _ _ _ => by positivity)

variable [Fintype I]

theorem liveTime_sum (r q : ℕ) (hr : windows m R) :
    (∑ i, liveTime R m r q i) ≤ harmonicTail m r := by
  unfold liveTime harmonicTail
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc (le_max_left r q) (le_refl m)) (fun _ _ _ => by positivity))
  refine sum_le_sum (fun t ht => ?_)
  have hp : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp ht).1)
  rw [← sum_filter, show univ.filter (· ∈ R t) = R t by ext; simp, sum_const,
    nsmul_eq_mul, hr.1 t (mem_Ioc.mp ht).2]
  field_simp
  exact le_rfl

theorem liveTime_eval (R : ℕ → Finset I) (m r q : ℕ) (π : I ≃ V) (f : V → ℝ) :
    (∑ i, liveTime R m r q i * f (π i)) =
    ∑ t ∈ Ioc (max r q) m, (∑ v ∈ sites R π t, f v) / (t:ℝ)^2 := by
  simp only [liveTime, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun t _ => ?_)
  rw [← sum_filter, show univ.filter (· ∈ R t) = R t by ext; simp, sites, sum_map,
    ← mul_sum]
  simp only [Equiv.coe_toEmbedding]
  ring

/-- Number of prescribed labels interacting with the given site. -/
def touches (H : V → Finset V) (U : Finset I) (a : I → V) (v : V) : ℝ :=
  ∑ i ∈ U, if v ∈ H (a i) then 1 else 0

omit [Fintype I] in
theorem touches_bounds (H : V → Finset V) (U : Finset I) (a : I → V) (v : V) :
    0 ≤ touches H U a v ∧ touches H U a v ≤ U.card := by
  rw [touches, sum_boole]
  exact ⟨by positivity, Nat.cast_le.mpr (card_filter_le _ _)⟩

omit [Fintype I] in
theorem touches_sum (H : V → Finset V) (U : Finset I) (a : I → V) (T : Finset V) :
    ∑ v ∈ T, touches H U a v = ∑ i ∈ U, ((H (a i) ∩ T).card:ℝ) := by
  unfold touches
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_boole, show T.filter (· ∈ H (a i)) = H (a i) ∩ T by ext; simp [and_comm]]

variable [Fintype V]

omit [Fintype I] in
theorem touches_total (h : interactionModel D H Δ charge) (U : Finset I) (a : I → V) :
    (∑ v, touches H U a v) ≤ U.card * (D:ℝ) := by
  rw [touches_sum]
  simpa only [sum_const, nsmul_eq_mul, inter_univ] using sum_le_sum (s := U)
    (fun i _ => Nat.cast_le (α := ℝ) |>.mpr (h.1 (a i)))

/-- Local perturbation that pays for the interaction with prescribed labels. -/
def price (R : ℕ → Finset I) (H : V → Finset V) (m r : ℕ)
    (U : Finset I) (a : I → V) (i : I) (v : V) : ℝ :=
  Real.exp (16 * liveTime R m r U.card i * touches H U a v) - 1

omit [Fintype I] [Fintype V] in
theorem price_bound (R : ℕ → Finset I) (H : V → Finset V) (m r : ℕ)
    (U : Finset I) (hu : U.Nonempty) (a : I → V) (i : I) (v : V) :
    0 ≤ price R H m r U a i v ∧
    price R H m r U a i v ≤
      (16 * Real.exp 16) * liveTime R m r U.card i * touches H U a v := by
  have ht := liveTime_nonneg R m r U.card i
  obtain ⟨hn,hb⟩ := touches_bounds H U a v
  have hx := mul_le_mul (liveTime_bound R m r (card_pos.mpr hu) i) hb hn (by positivity)
  rw [one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hu).ne')] at hx
  let z := 16 * liveTime R m r U.card i * touches H U a v
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 16 := by unfold z; linarith
  have hi := increment z 0 hz
  rw [Real.exp_zero, sub_zero] at hi
  have he := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz') hz
  change 0 ≤ Real.exp z - 1 ∧ Real.exp z - 1 ≤ _
  refine ⟨sub_nonneg.mpr (Real.one_le_exp_iff.mpr hz), (hi.trans he).trans_eq ?_⟩
  unfold z
  ring

theorem price_total (hr : windows m R) (h : interactionModel D H Δ charge)
    (hs : sparse m r D) (U : Finset I) (hu : U.Nonempty) (a : I → V) :
    pinFactor 200 m * (∑ i, ∑ v, price R H m r U a i v) ≤ U.card := by
  have hk : 0 ≤ pinFactor 200 m := by unfold pinFactor; positivity
  have ht := liveTime_sum r U.card hr
  have hb := touches_total h U a
  have hn := harmonic_nonneg m r
  have hh : 0 ≤ ∑ v, touches H U a v :=
    sum_nonneg (fun v _ => (touches_bounds _ _ _ _).1)
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun v _ => (price_bound R H m r U hu a i v).2
  simp_rw [← mul_sum] at h₁
  rw [← sum_mul, ← mul_sum] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ hk).trans ?_
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ 16 * Real.exp 16)) hb hh (by positivity)
  refine (mul_le_mul_of_nonneg_left h₂ hk).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hs.2.2 (Nat.cast_nonneg (α := ℝ) U.card)]

omit [Fintype V] in
theorem price_eval (R : ℕ → Finset I) (H : V → Finset V) (m r : ℕ)
    (U : Finset I) (a : I → V) (π : I ≃ V) :
    (∑ i, Real.log (1 + price R H m r U a i (π i))) =
      16 * ∑ t ∈ Ioc (max r U.card) m,
        (∑ e ∈ sites R π t, touches H U a e) / (t:ℝ)^2 := by
  rw [← liveTime_eval, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [price, add_sub_cancel, Real.log_exp, mul_assoc]

end RankTilt
