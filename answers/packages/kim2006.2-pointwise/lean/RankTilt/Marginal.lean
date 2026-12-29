module

public import RankTilt.Crossing

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

section Expectation

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem mean_nonneg {F g : Ω → ℝ} {b : ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ mean F b g :=
  sum_nonneg (fun i _ => mul_nonneg (tilted_pos F b i).le (hg i))

theorem mean_abs (F g : Ω → ℝ) (b : ℝ) :
    |mean F b g| ≤ mean F b (fun x => |g x|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun x _ => ?_))
  rw [abs_mul,abs_of_pos (tilted_pos _ _ _)]

omit [Nonempty Ω] in
theorem mean_mul (F g : Ω → ℝ) (b c : ℝ) :
    mean F b (fun x => g x * c) = mean F b g * c := by
  simp only [mean,sum_mul,mul_assoc]

omit [Nonempty Ω] in
theorem mean_div (F g : Ω → ℝ) (b c : ℝ) :
    mean F b (fun x => g x / c) = mean F b g / c := by
  simp only [div_eq_mul_inv,mean_mul]

omit [Nonempty Ω] in
theorem mean_zero (F g : Ω → ℝ) :
    mean F 0 g = (∑ x, g x) / Fintype.card Ω := by
  simp [mean,tilted,partition,div_eq_mul_inv,← sum_mul,mul_comm]

omit [Nonempty Ω] in
theorem mean_zero_reindex (F g : Ω → ℝ) (σ : Equiv.Perm Ω) :
    mean F 0 (fun x => g (σ x)) = mean F 0 g := by
  rw [mean_zero,mean_zero,Equiv.sum_comp σ]

omit [Nonempty Ω] in
theorem mean_zero_swap {Y : Type} [Fintype Y] (F : Ω → ℝ) (b : ℝ) (g : Ω → Y → ℝ) :
    (∑ y, mean F b (fun x => g x y)) = mean F b (fun x => ∑ y, g x y) :=
  (mean_sum F b univ (fun y x => g x y)).symm

private theorem exp_near {x : ℝ} (h : |x| ≤ 1/2) :
    Real.exp x ≤ 2 ∧ |Real.exp x - 1| ≤ 2*|x| := by
  have hh := (abs_le.mp h).2
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  have hb : Real.exp x ≤ 2 := by nlinarith [Real.exp_pos x]
  refine ⟨hb,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [Real.add_one_le_exp x,neg_le_abs x,abs_nonneg x]
  · nlinarith [le_abs_self x,Real.exp_pos x,abs_nonneg x]

end Expectation

variable {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
variable {H : V → Finset V} {a b : ℝ}

theorem regime_card : Fintype.card V = m := by
  obtain ⟨π⟩ := (inferInstance : Nonempty (Fin m ≃ V))
  exact (Fintype.card_congr π.symm).trans (Fintype.card_fin _)

theorem weight_change (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 20)
    (σ : Equiv.Perm V) (hs : ∀ i, i ∉ U → σ i = i) (π : Fin m ≃ V) :
    let w := tilted (pairExponent m H a) b
    w (relabel m σ π) ≤ 2 * w π ∧
    |w (relabel m σ π) - w π| ≤ 4*a*D*(∑ i ∈ U, rankCost π i) * w π := by
  let F := pairExponent m H a
  let x := b * (F (relabel m σ π) - F π)
  have ha := hr.2.2.1
  have hx : |x| ≤ 2*a*D*(∑ i ∈ U, rankCost π i) := by
    unfold x
    rw [abs_mul,abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans (pairOscillation h ha U σ hs π)
  have hs' := sum_le_card_nsmul U (rankCost π) (harmonicTail m 0) (fun i _ => cost_top _ _)
  rw [nsmul_eq_mul] at hs'
  have hu' : (U.card:ℝ) ≤ 20 := by exact_mod_cast hu
  have hl : |x| ≤ 1/2 := by
    apply hx.trans
    apply (mul_le_mul_of_nonneg_left (hs'.trans
      (mul_le_mul_of_nonneg_right hu' (harmonic_nonneg _ _))) (by positivity)).trans
    linarith [hr.2.2.2]
  have he : tilted F b (relabel m σ π) = Real.exp x * tilted F b π := by
    rw [tilted,tilted,← mul_div_assoc,← Real.exp_add]
    congr 2
    unfold x
    ring
  have hp := (tilted_pos F b π).le
  change tilted F b (relabel m σ π) ≤ _ ∧ |tilted F b (relabel m σ π) - _| ≤ _
  rw [he,← sub_one_mul,abs_mul,abs_of_nonneg hp]
  exact ⟨mul_le_mul_of_nonneg_right (exp_near hl).1 hp,
    mul_le_mul_of_nonneg_right ((exp_near hl).2.trans (by linarith)) hp⟩

/-- Given any nonnegative statistic on a bounded label set, control the rank cost of one exterior label. -/
theorem exteriorCost {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 10)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) (hp : ∀ π, 0 ≤ g π)
    (i : V) (hi : i ∉ U) (f : Fin m → ℝ) (hf : ∀ r, 0 ≤ f r) :
    mean (pairExponent m H a) b (fun π => g π * f (π.symm i)) ≤
      6 * ((∑ r, f r)/(m:ℝ)) * mean (pairExponent m H a) b g := by
  let F := pairExponent m H a
  let T := Uᶜ
  let W := fun j => mean F b (fun π => g π * f (π.symm j))
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := hr.1; omega)
  have hc : 2*(T.card:ℝ) ≥ m := by
    have Hc : Fintype.card V = m := regime_card
    show (m:ℝ) ≤ 2*(T.card:ℝ)
    exact_mod_cast (show m ≤ 2*T.card by
      unfold T
      rw [card_compl,Hc]
      have := hr.1
      omega)
  have hj (j : V) (hj : j ∈ T) : W i ≤ 2 * W j := by
    have hn := mem_compl.mp hj
    let σ := Equiv.swap i j
    have hs : ∀ k, k ∉ ({i,j} : Finset V) → σ k = k := by
      intro k hk
      exact Equiv.swap_apply_of_ne_of_ne
        (fun he => hk (he ▸ mem_insert_self _ _))
        (fun he => hk (he ▸ mem_insert_of_mem (mem_singleton_self _)))
    have hu' : ({i,j} : Finset V).card ≤ 20 := by
      simpa using (card_insert_le i ({j} : Finset V)).trans (by simp)
    have hs' (π : Fin m ≃ V) : g (relabel m σ π) = g π := by
      refine hg _ _ (fun k hk => ?_)
      rw [rank_relabel,hs k (by simp; grind)]
    unfold W mean
    rw [← Equiv.sum_comp (relabel m σ),mul_sum]
    refine sum_le_sum (fun π _ => ?_)
    dsimp only
    rw [hs' π,rank_relabel,show σ i = j from Equiv.swap_apply_left _ _,
      ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right (weight_change h hr hb _ hu' σ hs π).1
      (mul_nonneg (hp π) (hf _))
  have he : (T.card:ℝ) * W i ≤ 2 * ((∑ r, f r) * mean F b g) := by
    calc
      _ = ∑ _j ∈ T, W i := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 2 * ∑ j ∈ T, W j := by rw [mul_sum]; exact sum_le_sum hj
      _ ≤ 2 * ∑ j, W j := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun j _ _ => mean_nonneg (fun π => mul_nonneg (hp π) (hf _)))) (by norm_num)
      _ = _ := by
        rw [mul_comm (∑ r, f r),← mean_mul]
        simp only [W,mean,← mul_assoc]
        rw [sum_comm]
        simp only [← mul_sum,Equiv.sum_comp]
  have hp' : 0 ≤ W i := mean_nonneg (fun π => mul_nonneg (hp π) (hf _))
  have hv : 0 ≤ (∑ r, f r) * mean F b g :=
    mul_nonneg (sum_nonneg (fun _ _ => hf _)) (mean_nonneg hp)
  change W i ≤ 6 * _ * mean F b g
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc hp']


end RankTilt
