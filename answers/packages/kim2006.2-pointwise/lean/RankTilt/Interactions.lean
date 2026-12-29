module

public import RankTilt.RankCost

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} {m D : ℕ} {H : V → Finset V}

theorem rank_relabel (σ : Equiv.Perm V) (π : Fin m ≃ V) (i : V) :
    (relabel m σ π).symm i = π.symm (σ i) := rfl

theorem present_relabel (σ : Equiv.Perm V) (π : Fin m ≃ V) (t : ℕ) (i : V) :
    present (relabel m σ π) t i = present π t (σ i) := rfl

theorem permute_inside {U : Finset V} {σ : Equiv.Perm V}
    (hs : ∀ i, i ∉ U → σ i = i) (i : V) : i ∈ U ↔ σ i ∈ U := by
  constructor
  · intro hi
    by_contra hn
    exact hn ((σ.injective (hs _ hn)).symm ▸ hi)
  · intro hi
    by_contra hn
    exact hn (hs _ hn ▸ hi)

theorem inside_sum {U : Finset V} {σ : Equiv.Perm V}
    (hs : ∀ i, i ∉ U → σ i = i) (π : Fin m ≃ V) (t : ℕ) :
    (∑ i ∈ U, present (relabel m σ π) t i) = ∑ i ∈ U, present π t i :=
  sum_equiv σ (permute_inside hs) (fun _ _ => rfl)

theorem tie_bounds (H : V → Finset V) (i j : V) : 0 ≤ tie H i j ∧ tie H i j ≤ 1 := by
  unfold tie
  split <;> norm_num

theorem tie_symm (h : pairModel D H) (i j : V) : tie H i j = tie H j i := by
  simp only [tie,h.2.2 i j]

variable [Fintype V]

def bilinear (H : V → Finset V) (x y : V → ℝ) : ℝ :=
  ∑ i, x i * ∑ j ∈ H i, y j

theorem tie_expand (H : V → Finset V) (i : V) (y : V → ℝ) :
    (∑ j ∈ H i, y j) = ∑ j, tie H i j * y j := by
  simp [tie,ite_mul]

theorem bilinear_symm (h : pairModel D H) (x y : V → ℝ) :
    bilinear H x y = bilinear H y x := by
  simp only [bilinear,tie_expand,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [tie_symm h j i]
  ring

theorem bilinear_sub (H : V → Finset V) (x y z : V → ℝ) :
    bilinear H (x-y) z = bilinear H x z - bilinear H y z := by
  simp only [bilinear,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem bilinear_sub' (H : V → Finset V) (x y z : V → ℝ) :
    bilinear H z (x-y) = bilinear H z x - bilinear H z y := by
  simp only [bilinear,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem bilinear_diff (h : pairModel D H) (x y : V → ℝ) :
    bilinear H x x - bilinear H y y =
      bilinear H (x-y) x + bilinear H (x-y) y := by
  rw [bilinear_sub,bilinear_sub,bilinear_symm h y x]
  ring

theorem livePairs_diff (h : pairModel D H) (π ρ : Fin m ≃ V) (t : ℕ) :
    livePairs H t π - livePairs H t ρ =
      (∑ i, (present π t i - present ρ t i) *
          ((∑ j ∈ H i, present π t j) + ∑ j ∈ H i, present ρ t j)) / 2 := by
  change bilinear H (present π t) _ / 2 - bilinear H (present ρ t) _ / 2 = _
  rw [← sub_div,bilinear_diff h]
  simp only [bilinear,Pi.sub_apply,mul_add,sum_add_distrib]

theorem livePairs_moved {U : Finset V} {σ : Equiv.Perm V}
    (h : pairModel D H) (hs : ∀ i, i ∉ U → σ i = i) (π : Fin m ≃ V)
    (t : ℕ) (c : ℝ) :
    livePairs H t (relabel m σ π) - livePairs H t π =
      (∑ i ∈ U, (present π t (σ i) - present π t i) *
        ((∑ j ∈ H i, present π t (σ j)) + (∑ j ∈ H i, present π t j) - c)) / 2 := by
  rw [livePairs_diff h]
  simp only [present_relabel,mul_sub,sum_sub_distrib,← sum_mul]
  have hzero : (∑ i ∈ U, (present π t (σ i)-present π t i)) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (inside_sum hs π t)
  rw [← sum_sub_distrib,hzero,zero_mul,sub_zero]
  symm
  congr 1
  refine sum_subset (subset_univ U) (fun i _ hi => ?_)
  rw [hs i hi,sub_self,zero_mul]

theorem livePairs_change {U : Finset V} {σ : Equiv.Perm V}
    (h : pairModel D H) (hs : ∀ i, i ∉ U → σ i = i) (π : Fin m ≃ V)
    (t : ℕ) (c L : ℝ)
    (hj : ∀ i ∈ U, |(∑ j ∈ H i, present π t (σ j)) +
        (∑ j ∈ H i, present π t j) - c| ≤ 2 * L) :
    |livePairs H t (relabel m σ π) - livePairs H t π| ≤
      2 * L * ∑ i ∈ U, present π t i := by
  rw [livePairs_moved h hs π t c,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num),
    div_le_iff₀ (by norm_num)]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ U, (present π t (σ i) + present π t i) * (2*L) := by
      refine sum_le_sum (fun i hi => ?_)
      rw [abs_mul]
      have ha := abs_sub (present π t (σ i)) (present π t i)
      rw [abs_of_nonneg (present_nonneg _ _ _),abs_of_nonneg (present_nonneg _ _ _)] at ha
      exact mul_le_mul ha (hj i hi) (abs_nonneg _)
        (add_nonneg (present_nonneg _ _ _) (present_nonneg _ _ _))
    _ = _ := by
      rw [← sum_mul,sum_add_distrib,show (∑ i ∈ U, present π t (σ i)) =
        (∑ i ∈ U, present π t i) from inside_sum hs π t]
      ring

theorem exponent_change (H : V → Finset V) {a : ℝ} (ha : 0 ≤ a)
    (π ρ : Fin m ≃ V) :
    |pairExponent m H a π - pairExponent m H a ρ| ≤
      a * ∑ t ∈ Ioc 0 m, |livePairs H t π - livePairs H t ρ| / t := by
  rw [pairExponent,pairExponent,← mul_sub,← sum_sub_distrib,abs_mul,abs_neg,abs_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans_eq ?_) ha
  simp only [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]

/-- The cost of permuting a set of labels is controlled by their harmonic contributions. -/
theorem pairOscillation {V : Type} [Fintype V] {m D : ℕ} {H : V → Finset V}
    {a : ℝ} (h : pairModel D H) (ha : 0 ≤ a) (U : Finset V) (σ : Equiv.Perm V)
    (hs : ∀ i, i ∉ U → σ i = i) (π : Fin m ≃ V) :
    |pairExponent m H a (relabel m σ π) - pairExponent m H a π| ≤
      2*a*D * ∑ i ∈ U, rankCost π i := by
  have ht (t : ℕ) : |livePairs H t (relabel m σ π) - livePairs H t π| ≤
      2 * D * ∑ i ∈ U, present π t i := by
    refine livePairs_change h hs π t 0 D (fun i _ => ?_)
    have hl (ρ : Fin m ≃ V) : (∑ j ∈ H i, present ρ t j) ≤ D := by
      have hu := sum_le_card_nsmul (H i) (present ρ t) 1 (fun j _ => present_le ρ t j)
      simpa [h.1 i] using hu
    have hn (ρ : Fin m ≃ V) : 0 ≤ ∑ j ∈ H i, present ρ t j :=
      sum_nonneg (fun _ _ => present_nonneg _ _ _)
    rw [sub_zero,abs_of_nonneg (add_nonneg (sum_nonneg (fun _ _ => present_nonneg _ _ _)) (hn π)),two_mul]
    exact add_le_add (hl (relabel m σ π)) (hl π)
  apply (exponent_change H ha _ _).trans
  calc
    _ ≤ a * ∑ t ∈ Ioc 0 m, 2 * D * (∑ i ∈ U, present π t i) / t := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ =>
        div_le_div_of_nonneg_right (ht t) (by positivity))) ha
    _ = _ := by
      simp only [div_eq_mul_inv,mul_assoc,sum_mul,← mul_sum]
      rw [sum_comm]
      simp only [← div_eq_mul_inv,rank_cost_sum]
      ring


end RankTilt
