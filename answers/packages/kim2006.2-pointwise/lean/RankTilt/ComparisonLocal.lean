module

public import RankTilt.Marginal
public import RankTilt.Relocation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m D : ℕ} {H : V → Finset V} {a b : ℝ}

private def action (π : Fin m ≃ V) : Equiv.Perm V ≃ (Fin m ≃ V) where
  toFun σ := relabel m σ π
  invFun ρ := ρ.symm.trans π
  left_inv σ := by ext i; change π (π.symm (σ i)) = σ i; simp
  right_inv ρ := by ext i; change ρ (π.symm (π i)) = ρ i; simp

private theorem action_cost (π : Fin m ≃ V) (i : V) :
    (∑ σ : Equiv.Perm V, rankCost π (σ i)) = Fintype.card (Equiv.Perm V) := by
  have he (j : V) :
      (∑ σ : Equiv.Perm V, rankCost π (σ i)) = ∑ σ : Equiv.Perm V, rankCost π (σ j) := by
    let σ := Equiv.swap i j
    let e := Equiv.equivCongr σ (Equiv.refl V)
    refine Fintype.sum_equiv e _ _ (fun ρ => ?_)
    change rankCost π (ρ i) = rankCost π (ρ ((Equiv.swap i j).symm j))
    simp
  have hc : (Fintype.card V : ℝ) = m := by
    exact_mod_cast (Fintype.card_congr π.symm).trans (Fintype.card_fin _)
  have hp : (0:ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  apply mul_left_cancel₀ hp.ne'
  calc
    _ = ∑ j : V, ∑ σ : Equiv.Perm V, rankCost π (σ j) := by
      rw [← nsmul_eq_mul,← card_univ,← sum_const]
      exact sum_congr rfl (fun j _ => he j)
    _ = _ := by
      rw [sum_comm]
      simp only [Equiv.sum_comp,(rankCosts π m le_rfl).1,sum_const,nsmul_eq_mul,
        card_univ,hc,mul_comm]

private theorem move_permutation (U : Finset V) (σ : Equiv.Perm V) :
    ∃ τ : Equiv.Perm V, (∀ i, i ∉ U ∪ U.map σ.toEmbedding → τ i = i) ∧
      ∀ i ∈ U, τ i = σ i := by
  let d : ↥U ↪ V := (Function.Embedding.subtype (· ∈ U)).trans σ.toEmbedding
  obtain ⟨τ,hτ,he⟩ := supported_extension U d
  have ht (i : V) (hi : i ∈ U) : τ i = σ i := he ⟨i,hi⟩
  refine ⟨τ,?_,ht⟩
  intro i hi
  apply hτ i (fun h => hi (mem_union_left _ h))
  intro j hj h
  exact hi (mem_union_right _ (mem_map.mpr ⟨j,hj,(ht j hj).symm.trans h⟩))

variable [Nonempty (Fin m ≃ V)]

private theorem compare_one (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 10)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) (σ : Equiv.Perm V) :
    let F := pairExponent m H a
    |mean F b g - mean F b (fun π => g (relabel m σ π))| ≤
      4*a*D * mean F b (fun π => |g π| * ∑ i ∈ U, (rankCost π i + rankCost π (σ i))) := by
  obtain ⟨τ,hτ,he⟩ := move_permutation U σ
  let T := U ∪ U.map σ.toEmbedding
  let F := pairExponent m H a
  let w := tilted F b
  have ht : T.card ≤ 20 := by
    apply (card_union_le _ _).trans
    rw [card_map]
    omega
  have hτ' (i : V) (hi : i ∉ T) : τ.symm i = i := τ.symm_apply_eq.mpr (hτ i hi).symm
  have he' (π : Fin m ≃ V) : g (relabel m σ (relabel m τ.symm π)) = g π := by
    refine hg _ _ (fun i hi => ?_)
    rw [rank_relabel,rank_relabel,← he i hi,τ.symm_apply_apply]
  have hs (π : Fin m ≃ V) :
      |w (relabel m τ.symm π)-w π| ≤ 4*a*D*
        (∑ i ∈ U, (rankCost π i + rankCost π (σ i))) * w π := by
    have hl := sum_union_inter (s₁:=U) (s₂:=U.map σ.toEmbedding) (f:=rankCost π)
    rw [sum_map] at hl
    have hh : (∑ i ∈ T, rankCost π i) ≤
        ∑ i ∈ U, (rankCost π i + rankCost π (σ i)) := by
      rw [sum_add_distrib]
      exact (le_add_of_nonneg_right (sum_nonneg (fun i _ => cost_nonneg π i))).trans_eq hl
    have ha := hr.2.2.1
    exact (weight_change h hr hb T ht τ.symm hτ' π).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
        (tilted_pos _ _ _).le)
  dsimp only
  unfold mean
  rw [← Equiv.sum_comp (relabel m τ.symm) (fun π => tilted F b π * g (relabel m σ π)),
      ← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun π _ => ?_))
  change |w π*g π - w (relabel m τ.symm π)*g (relabel m σ (relabel m τ.symm π))| ≤
    4*a*D * (w π * (|g π| * _))
  rw [he',← sub_mul,abs_mul,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_right (hs π) (abs_nonneg _)).trans_eq (by ring)


private theorem action_mean (F g : (Fin m ≃ V) → ℝ) (b : ℝ) :
    (∑ σ : Equiv.Perm V, mean F b (fun π => g (relabel m σ π))) =
      Fintype.card (Equiv.Perm V) * mean F 0 g := by
  have hs (π : Fin m ≃ V) : (∑ σ : Equiv.Perm V, g (relabel m σ π)) = ∑ ρ, g ρ :=
    Equiv.sum_comp (action π) g
  rw [mean_zero_swap F b (fun π σ => g (relabel m σ π))]
  simp only [hs,mean_const,mean_zero]
  obtain ⟨π⟩ := (inferInstance : Nonempty (Fin m ≃ V))
  rw [Fintype.card_congr (action π),mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- A bounded set of labels has an explicit additive comparison with uniform ranks. -/
theorem localComparison {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset V) (hu : U.card ≤ 10)
    (g : (Fin m ≃ V) → ℝ) (hg : rankSupport U g) :
    |mean (pairExponent m H a) b g - mean (pairExponent m H a) 0 g| ≤
      100 * a * D * mean (pairExponent m H a) b
        (fun π => |g π| * (1 + ∑ i ∈ U, rankCost π i)) := by
  let F := pairExponent m H a
  let M := (Fintype.card (Equiv.Perm V) : ℝ)
  have hm : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hc (π : Fin m ≃ V) :
      (∑ σ : Equiv.Perm V, ∑ i ∈ U, (rankCost π i + rankCost π (σ i))) =
        M * (U.card + ∑ i ∈ U, rankCost π i) := by
    rw [sum_comm]
    simp only [sum_add_distrib,action_cost,sum_const,nsmul_eq_mul,card_univ,← mul_sum]
    unfold M
    ring
  have ha := hr.2.2.1
  apply le_of_mul_le_mul_left _ hm
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm,mul_sub,← action_mean F g b]
  calc
    _ = |∑ σ : Equiv.Perm V, (mean F b g - mean F b (fun π => g (relabel m σ π)))| := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
    _ ≤ 4*a*D * ∑ σ : Equiv.Perm V, mean F b
        (fun π => |g π| * ∑ i ∈ U, (rankCost π i + rankCost π (σ i))) := by
      rw [mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun σ _ => compare_one h hr hb U hu g hg σ))
    _ ≤ _ := by
      rw [mean_zero_swap F b (fun π (σ : Equiv.Perm V) => |g π| * ∑ i ∈ U, (rankCost π i + rankCost π (σ i)))]
      rw [← mean_scale,← mean_scale,← mean_scale]
      refine mean_mono F b (fun π => ?_)
      rw [← mul_sum,hc π]
      have hu' : (U.card:ℝ) ≤ 10 := by exact_mod_cast hu
      have hs : 0 ≤ ∑ i ∈ U, rankCost π i := sum_nonneg (fun i _ => cost_nonneg _ _)
      have hpos : 0 ≤ M * a * D * |g π| := by positivity
      have hh : 4 * (U.card + ∑ i ∈ U, rankCost π i) ≤
        100 * (1 + ∑ i ∈ U, rankCost π i) := by linarith
      linear_combination M * a * D * |g π| * hh


end RankTilt
