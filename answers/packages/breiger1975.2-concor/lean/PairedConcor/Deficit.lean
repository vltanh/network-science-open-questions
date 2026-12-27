module

public import PairedConcor.Ascent

@[expose] public section
open Finset Filter Topology
open scoped Matrix
noncomputable section

namespace PairedConcor

variable {I : Type} [Fintype I] {R : Matrix I I ℝ}

private lemma tangent_bound (h : Corr R) (d : Resolution R)
    {a b : I → ℝ} {T C : ℝ} (ha : ∑ i, a i = T) (hb : ∑ l, b l ^ 2 = T)
    (hc : ∀ i l, a i - b l ≤ C * (d.lam l - mass R i) ^ 2) :
    T - energy R ≤ 2 * C * d.total := by
  have he : (∑ i, ∑ l, (a i - b l) * d.X l i ^ 2) =
      T - ∑ l, b l * d.lam l := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, d.unit h, mul_one, ha]
    rw [sum_comm (f := fun i l => b l * d.X l i ^ 2)]
    simp only [← mul_sum, d.norm]
  calc
    T - energy R ≤ 2 * (T - ∑ l, b l * d.lam l) := by
      have hl : 2 * (∑ l, b l * d.lam l) ≤ T + energy R := by
        rw [← hb, d.potential, ← sum_add_distrib, mul_sum]
        exact sum_le_sum fun l _ => by nlinarith [sq_nonneg (b l - d.lam l)]
      linarith
    _ ≤ 2 * C * d.total := by
      rw [← he, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simp only [Resolution.total, Resolution.variance, mul_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro l _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc i l) (sq_nonneg _)

private lemma coefficient_limit {m f : ℕ → I → ℝ} {a b : I → ℝ}
    (hm : Tendsto m atTop (𝓝 a)) (hf : Tendsto f atTop (𝓝 b)) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∀ i l, a i - b l ≤ C * (f t l - m t i) ^ 2 := by
  let c := fun p : I × I => 4 / (a p.1 - b p.2)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 0 C, eventually_all.mpr fun i => eventually_all.mpr fun l => ?_⟩
  by_cases h : a i - b l ≤ 0
  · exact Eventually.of_forall fun _ => h.trans (mul_nonneg (le_max_left _ _) (sq_nonneg _))
  have hp := lt_of_not_ge h
  have hc : 4 / (a i - b l) ≤ max 0 C :=
    (hC (Set.mem_range_self (f := c) (i, l))).trans (le_max_right _ _)
  have ht := (tendsto_pi_nhds.mp hm i).sub (tendsto_pi_nhds.mp hf l)
  filter_upwards [ht.eventually_const_lt (show (a i - b l) / 2 < a i - b l by linarith)]
    with t ht'
  calc
    _ ≤ 4 / (a i - b l) * (f t l - m t i) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      nlinarith [pow_le_pow_left₀ (half_pos hp).le ht'.le 2]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

/-- Along a sequence with converging potential the deficit is eventually
bounded by a constant times the spectral variance. See `lem:deficit`. -/
theorem deficit {A : ℕ → Matrix I I ℝ} (h : ∀ t, Corr (A t))
    (d : ∀ t, Resolution (A t)) {T : ℝ} (ht : Tendsto (fun t => energy (A t)) atTop (𝓝 T)) :
    ∃ N : ℕ, ∀ t ≥ N, T - energy (A t) ≤ 2 * (N : ℝ) * (d t).total := by
  by_contra! hn
  choose k hk hv using hn
  let u := fun j => (mass (A (k j)), (d (k j)).lam)
  let top : I → ℝ := fun _ => Fintype.card I
  have hu : ∀ j, u j ∈ Set.Icc (0 : (I → ℝ) × (I → ℝ)) (top, top) := fun j =>
    ⟨⟨fun i => ((h (k j)).pos i).le, (d (k j)).nonneg⟩,
      ⟨(h (k j)).mass_le, (d (k j)).bounded (h (k j))⟩⟩
  obtain ⟨⟨a,b⟩, _, g, hg, hg'⟩ := isCompact_Icc.tendsto_subseq hu
  have hm : Tendsto (fun j => mass (A (k (g j)))) atTop (𝓝 a) := hg'.fst_nhds
  have hf : Tendsto (fun j => (d (k (g j))).lam) atTop (𝓝 b) := hg'.snd_nhds
  have hkg : Tendsto (fun j => k (g j)) atTop atTop :=
    tendsto_atTop_mono (fun j => hk (g j)) hg.tendsto_atTop
  have hT : Tendsto (fun j => energy (A (k (g j)))) atTop (𝓝 T) := ht.comp hkg
  have ha : ∑ i, a i = T := by
    exact tendsto_nhds_unique (tendsto_finsetSum univ fun i _ => tendsto_pi_nhds.mp hm i) hT
  have hb : ∑ l, b l ^ 2 = T := by
    simp only [(d _).potential] at hT
    exact tendsto_nhds_unique
      (tendsto_finsetSum univ fun l _ => (tendsto_pi_nhds.mp hf l).pow 2) hT
  obtain ⟨C, hc⟩ := coefficient_limit hm hf
  have hlarge : Tendsto (fun j => (g j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg.tendsto_atTop
  obtain ⟨j, hcoeff, hj⟩ := (hc.and (hlarge.eventually_ge_atTop C)).exists
  have he := tangent_bound (h (k (g j))) (d (k (g j))) ha hb hcoeff
  exact (hv (g j)).not_ge (he.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num))
      (d (k (g j))).total_nonneg))

end PairedConcor
