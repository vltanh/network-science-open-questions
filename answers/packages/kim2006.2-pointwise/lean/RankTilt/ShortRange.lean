module

public import RankTilt.Level

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m D t k j q : ℕ}
variable {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
variable {π : Fin m ≃ V} {L α : ℝ}

theorem log_high (hd : terminalModel D H Δ charge) (π : Fin m ≃ V)
    (ht : t ∈ Ioc 0 m) (hL : 1 ≤ L) (hx : L < stepLog Δ π t) :
    1/2 < level Δ π t := by
  have he := Real.add_one_le_exp L
  have hh := Real.exp_lt_exp.mpr hx
  have hv := (level_bounds hd π ht).2.1
  rw [stepLog,Real.exp_neg,Real.exp_log (sub_pos.mpr hv),←one_div,lt_div_iff₀ (sub_pos.mpr hv)] at hh
  nlinarith

omit [Fintype V] in
theorem split_moderate (j : ℕ) (Δ : Finset V → ℝ) (L : ℝ) (π : Fin m ≃ V)
    (h : ¬moderate Δ j L π) :
    ∃ q ∈ Ioc j m, L < stepLog Δ π q ∧ moderate Δ q L π := by
  let A := (Ioc j m).filter fun t => L < stepLog Δ π t
  have hA : A.Nonempty := by
    unfold moderate at h
    push Not at h
    obtain ⟨t,ht,hx⟩ := h
    exact ⟨t,mem_filter.mpr ⟨ht,hx⟩⟩
  let q := A.max' hA
  have hh := mem_filter.mp (A.max'_mem hA)
  refine ⟨q,hh.1,hh.2,fun t ht => ?_⟩
  by_contra! hn
  have hm : t ∈ A := mem_filter.mpr ⟨Ioc_subset_Ioc (mem_Ioc.mp hh.1).1.le le_rfl ht,hn⟩
  exact (mem_Ioc.mp ht).1.not_ge (le_max' A t hm)

omit [Fintype V] in
theorem order_cut (Δ : Finset V → ℝ) (π : Fin m ≃ V) (k : ℕ) :
    orderGain m k (block m) Δ π =
      ∑ t ∈ Ioc 0 m, if k < t then gain (level Δ π t) else 0 := by
  rw [←sum_filter]
  have hh : (Ioc 0 m).filter (fun t => k < t) = Ioc k m := by
    ext t
    simp only [mem_filter,mem_Ioc]
    omega
  rw [hh]
  rfl

private theorem short_step (hd : terminalModel D H Δ charge) (hk : ℕ)
    (hL : 1 ≤ L) (ha : α ≤ 1/2) (hq : moderate Δ q L π) (ht : t ∈ Ioc 0 m) :
    stepLog Δ π t ≤ (if hk < t then gain (level Δ π t) else 0) +
      L*(if t ≤ hk then 1 else 0) + L*(if α < level Δ π t then 1 else 0) +
      (if t ≤ q then Real.log (2*q) else 0) := by
  have hL' : 0 ≤ L := by linarith
  have hh : 0 ≤ (if hk < t then gain (level Δ π t) else 0) := by
    split
    · exact (gain_range hd.model _).1
    exact le_rfl
  have hp : 0 ≤ L*(if t ≤ hk then 1 else 0) := by split <;> positivity
  have he : 0 ≤ L*(if α < level Δ π t then 1 else 0) := by split <;> positivity
  by_cases hb : t ≤ q
  · rw [ite_eq_left hb]
    have hq' := (mem_Ioc.mp ht).1.trans_le hb
    exact ((Real.le_log_iff_exp_le (by positivity : 0 < 2*(q:ℝ))).mpr
      ((level_bounds hd π ht).2.2.trans (by gcongr))).trans
        (le_add_of_nonneg_left (add_nonneg (add_nonneg hh hp) he))
  rw [ite_eq_right hb,add_zero]
  have h := hq t (mem_Ioc.mpr ⟨lt_of_not_ge hb,(mem_Ioc.mp ht).2⟩)
  by_cases hs : t ≤ hk
  · rw [ite_eq_left hs,mul_one]
    linarith
  rw [ite_eq_left (lt_of_not_ge hs)]
  by_cases hx : α < level Δ π t
  · rw [ite_eq_left hx,mul_one]
    have hf := (gain_range hd.model (sites (block m) π t)).1
    unfold level
    linarith
  rw [ite_eq_right hx,mul_zero,add_zero,gain,ite_eq_left (by linarith)]
  exact le_add_of_nonneg_right hp

private theorem short_exp (hd : terminalModel D H Δ charge) (k : ℕ)
    (hL : 1 ≤ L) (ha : α ∈ Set.Ioc (0:ℝ) (1/2)) (hq : moderate Δ q L π) (hq' : q ≤ m) :
    Real.exp (∑ t ∈ Ioc 0 m, stepLog Δ π t) ≤
      Real.exp (orderGain m k (block m) Δ π) *
        (Real.exp (L*k) * (Real.exp (L*visits Δ α π) * (2*(q:ℝ))^q)) := by
  have h := sum_le_sum fun t ht => short_step hd k hL ha.2 hq (t:=t) ht
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←order_cut,←mul_sum,←mul_sum,
    ←visit_eq hd π ha.1,sum_boole,←sum_filter,sum_const,nsmul_eq_mul] at h
  have hh (r : ℕ) : ((Ioc 0 m).filter (fun t => t ≤ r)).card = min m r := by
    rw [show (Ioc 0 m).filter (fun t => t ≤ r) = Ioc 0 (min m r) by
      ext t; simp only [mem_Ioc,mem_filter]; omega,Nat.card_Ioc,Nat.sub_zero]
  rw [hh,hh,min_eq_right hq'] at h
  have hl : L*(min m k:ℕ) ≤ L*k := by
    have : 0 ≤ L := by linarith
    gcongr
    exact min_le_right _ _
  have he : Real.exp (q*(Real.log (2*q))) = (2*(q:ℝ))^q := by
    rcases Nat.eq_zero_or_pos q with h₀|hp
    · simp [h₀]
    rw [Real.exp_natCast_mul,Real.exp_log (by positivity)]
  rw [←he,←Real.exp_add,←Real.exp_add,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem short_point (hd : terminalModel D H Δ charge) (k : ℕ)
    (hL : 1 ≤ L) (ha : α ∈ Set.Ioc (0:ℝ) (1/2)) (π : Fin m ≃ V) :
    (if moderate Δ j L π then Real.exp (∑ t ∈ Ioc 0 m, stepLog Δ π t) else 0) ≤
      Real.exp (orderGain m k (block m) Δ π) * (Real.exp (L*k) *
        (Real.exp (L*visits Δ α π) +
          ∑ t ∈ Ioc 1 j, (2*(t:ℝ))^t *
            ((if (1:ℝ)/2 < level Δ π t then 1 else 0) * Real.exp (L*visits Δ α π)))) := by
  let Y := Real.exp (L*visits Δ α π)
  let W (t : ℕ) := (2*(t:ℝ))^t * ((if (1:ℝ)/2 < level Δ π t then 1 else 0) * Y)
  have hw (t) (_ : t ∈ Ioc 1 j) : 0 ≤ W t := by unfold W Y; split <;> positivity
  have hy : 0 ≤ Y := (Real.exp_pos _).le
  have hs := sum_nonneg hw
  split
  · rename_i hπ
    by_cases hn : moderate Δ 0 L π
    · refine (short_exp hd k hL ha hn (Nat.zero_le _)).trans ?_
      rw [pow_zero,mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hs) (Real.exp_pos _).le) (Real.exp_pos _).le
    obtain ⟨q,ht,hx,hq⟩ := split_moderate 0 Δ L π hn
    have hv := log_high hd π ht hL hx
    have hq' := mem_Ioc.mp ht
    have hm := hq'.1.trans_le hq'.2
    have ht' : q ∈ Ioc 1 j := by
      refine mem_Ioc.mpr ⟨?_,?_⟩
      · have h₀ : q ≠ 1 := by intro he; rw [he,level_one hd _ hm] at hv; norm_num at hv
        omega
      exact le_of_not_gt fun h => hx.not_ge (hπ q (mem_Ioc.mpr ⟨h,hq'.2⟩))
    refine (short_exp hd k hL ha hq hq'.2).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      (Real.exp_pos _).le
    apply le_add_of_nonneg_of_le hy
    simpa only [W,Y,ite_eq_left hv,one_mul,mul_comm _ ((2*(q:ℝ))^q)] using single_le_sum hw ht'
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (add_nonneg hy hs))

theorem partition_mean {Ω : Type} [Fintype Ω] [Nonempty Ω] (F g : Ω → ℝ) :
    (∑ x, Real.exp (F x) * g x) = partition F 1 * mean F 1 g := by
  have hp := partition_pos F 1
  unfold mean tilted
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [one_mul,←mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem restricted_cauchy {Ω : Type} [Fintype Ω] [Nonempty Ω] (F W Y : Ω → ℝ)
    {A B : ℝ} (hw : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hA : mean F 1 W ≤ A) (hB : mean F 1 (fun x => (Y x)^2) ≤ B) :
    mean F 1 (fun x => W x*Y x) ≤ Real.sqrt B * Real.sqrt A := by
  have h₀ : 0 ≤ mean F 1 W := mean_nonneg (fun x => (hw x).1)
  have hh (x : Ω) : 0 ≤ tilted F 1 x * W x := mul_nonneg (tilted_pos _ _ _).le (hw x).1
  have h := weighted_cauchy univ (fun x => tilted F 1 x*W x) Y hh
  have hu : (∑ x, tilted F 1 x*W x*(Y x)^2) ≤ B := by
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (tilted_pos _ _ _).le (hw x).2) (sq_nonneg _)).trans hB
  have hs := h.trans (mul_le_mul hA hu (sum_nonneg (fun x _ => mul_nonneg (hh x) (sq_nonneg _)))
    (h₀.trans hA))
  rw [mul_comm A] at hs
  have hp : 0 ≤ B := (mean_nonneg (fun x => sq_nonneg (Y x))).trans hB
  rw [←Real.sqrt_mul hp]
  exact Real.le_sqrt_of_sq_le (by simp only [mean,←mul_assoc]; exact hs)

/-- Bound the orders whose last almost blocked step occurs within the first j ranks. -/
theorem shortOrders {V : Type} [Fintype V] {m D k j : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}
    (hd : terminalModel D H Δ charge) (hp : sparse m k D) (hm : 0 < m) (hj : j ≤ m)
    {L α : ℝ} (hL : 1 ≤ L) (ha : α ∈ Set.Ioc (0:ℝ) (1/2)) :
    (∑ π : Fin m ≃ V, if moderate Δ j L π then
        Real.exp (∑ t ∈ Ioc 0 m, stepLog Δ π t) else 0) ≤
      partition (orderGain m k (block m) Δ) 1 * shortCost m D k j L α := by
  let F := orderGain m k (block m) Δ
  let Y (π : Fin m ≃ V) := Real.exp (L*visits Δ α π)
  let V₀ := visitCost m D L α
  let U (t : ℕ) (π : Fin m ≃ V) : ℝ := if (1:ℝ)/2 < level Δ π t then 1 else 0
  have hi := pins_order hm hd.model hp
  have he (π : Fin m ≃ V) : (Y π)^2 = Real.exp (2*L*visits Δ α π) := by
    unfold Y
    rw [sq,←Real.exp_add]
    congr 1
    ring
  have hB : mean F 1 (fun π => (Y π)^2) ≤ V₀ := by
    simp only [he]
    exact visitMoment hd.model hi ha.1 (by linarith)
  have h₁ := restricted_cauchy F (fun _ => 1) Y (fun _ => ⟨zero_le_one,le_rfl⟩)
    (mean_const F 1 1).le hB
  simp only [one_mul,Real.sqrt_one,mul_one] at h₁
  have h₂ (t : ℕ) (ht : t ∈ Ioc 1 j) :
      (2*(t:ℝ))^t * mean F 1 (fun π => U t π * Y π) ≤
        (2*(t:ℝ))^t * (Real.sqrt V₀ * Real.sqrt (levelCost m D t (1/2))) := by
    have hA : mean F 1 (U t) ≤ levelCost m D t (1/2) :=
      levelTail hd.model hi (Ioc_subset_Ioc (Nat.zero_le 1) hj ht) (by norm_num)
    exact mul_le_mul_of_nonneg_left (restricted_cauchy F (U t) Y
      (fun _ => by unfold U; split <;> norm_num) hA hB) (by positivity)
  refine (sum_le_sum fun π _ => short_point hd k hL ha π).trans ?_
  rw [partition_mean]
  refine mul_le_mul_of_nonneg_left ?_ (partition_pos _ _).le
  simp only [mean_scale,mean_add,mean_sum]
  unfold shortCost
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add h₁ (sum_le_sum h₂)).trans_eq ?_) (Real.exp_pos _).le
  rw [mul_add,mul_one,mul_sum]
  exact congrArg _ (sum_congr rfl fun t _ => by unfold V₀; ring)

end RankTilt
