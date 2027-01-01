module

public import Entrance.Signs

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Fluctuation

open Signs

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Pair (n : ℕ) := Row n × Row n

variable {n : ℕ}

def mix (σ : Mask n) (z : Pair n) : Pair n :=
  (fun i => if σ i then z.1 i else z.2 i, fun i => if σ i then z.2 i else z.1 i)

def small (y a : Row n) (i : Fin n) := if y i ≤ 1 ∧ a i ≤ 2 then y i else 0

def large (y a : Row n) (i : Fin n) := if 1 < y i ∧ 1/2 < a i then y i else 0

def budget (y a : Row n) := ∑ i, (small y a i)^2 + ∑ i, (large y a i)^2

abbrev Index (n : ℕ) := Option (Fin n ⊕ Fin n)

def clip (t : ℝ) := max (1/2) (min 2 t)

def candidate : Index n → Pair n → ℝ
  | none => fun _ => 1/2
  | some (.inl i) => fun z => clip (z.1 i)
  | some (.inr i) => fun z => clip (z.2 i)

private theorem clip_mem (t : ℝ) : clip t ∈ Set.Icc (1/2:ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem candidate_mem (j : Index n) (z : Pair n) :
    candidate j z ∈ Set.Icc (1/2:ℝ) 2 := by
  rcases j with _ | (j | j)
  · exact ⟨le_rfl, by norm_num [candidate]⟩
  · exact clip_mem _
  · exact clip_mem _

def discrepancy (y : Row n) (t : ℝ) (z : Pair n) :=
  (work y z.1 t - work y z.2 t)^2

/-- The squared uniform discrepancy between the workloads of independent
copies. Only the initial time and the arrivals in the interval matter. -/
def gap (y : Row n) : Pair n → ℝ :=
  univ.sup' univ_nonempty (fun j : Index n => fun z => discrepancy y (candidate j z) z)

theorem attains (y : Row n) (z : Pair n) :
    ∃ u ∈ Set.Icc (1/2:ℝ) 2, gap y z = (work y z.1 u - work y z.2 u)^2 := by
  unfold gap
  rw [Finset.sup'_apply]
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset (Index n)).Nonempty)
    (fun j => discrepancy y (candidate j z) z)
  exact ⟨candidate i z, candidate_mem i z, h⟩

theorem gap_le (y : Row n) (z : Pair n) : gap y z ≤ (2 * ∑ i, |y i|)^2 := by
  have hb : ∀ a : Row n, ∀ t, |work y a t| ≤ ∑ i, |y i| := by
    intro a t
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
  obtain ⟨u, _, he⟩ := attains y z
  rw [he, ← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have hh := abs_sub_le (work y z.1 u) 0 (work y z.2 u)
  rw [sub_zero, zero_sub, abs_neg] at hh
  linarith [hb z.1 u, hb z.2 u]

theorem gap_nonneg (y : Row n) (z : Pair n) : 0 ≤ gap y z := by
  obtain ⟨u, _, he⟩ := attains y z
  exact he.symm ▸ sq_nonneg _

private theorem clip_le {v u : ℝ} (hv : v ≤ u) (hu : u ∈ Set.Icc (1/2:ℝ) 2) :
    v ≤ clip v ∧ clip v ≤ u := by
  unfold clip
  rw [min_eq_right (hv.trans hu.2)]
  exact ⟨le_max_right _ _, max_le hu.1 hv⟩

theorem le_gap (y : Row n) (z : Pair n) {u : ℝ} (hu : u ∈ Set.Icc (1/2:ℝ) 2) :
    (work y z.1 u - work y z.2 u)^2 ≤ gap y z := by
  let A := univ.filter fun i : Index n => candidate i z ≤ u
  have hn : A.Nonempty := ⟨none, mem_filter.mpr ⟨mem_univ _, hu.1⟩⟩
  obtain ⟨j, hj, hm⟩ := exists_max_image A (fun j => candidate j z) hn
  have hju := (mem_filter.mp hj).2
  have hwork (a : Row n) (f : Fin n → Index n) (hf : ∀ i, candidate (f i) z = clip (a i)) :
      work y a u = work y a (candidate j z) := by
    unfold work marked
    apply sum_congr _ (fun _ _ => rfl)
    apply filter_congr
    intro i _
    constructor
    · intro hi
      obtain ⟨h1, h2⟩ := clip_le hi hu
      rw [← hf] at h1 h2
      exact h1.trans (hm _ (mem_filter.mpr ⟨mem_univ _, h2⟩))
    · exact fun h => h.trans hju
  rw [hwork z.1 (fun i => some (.inl i)) (fun _ => rfl),
    hwork z.2 (fun i => some (.inr i)) (fun _ => rfl), gap, Finset.sup'_apply]
  exact le_sup' (fun k => discrepancy y (candidate k z) z) (mem_univ j)

private theorem measurable_candidate (i : Index n) : Measurable (candidate i) := by
  rcases i with _ | (i | i)
  · exact measurable_const
  · change Measurable (fun z : Pair n => max (1/2:ℝ) (min 2 (z.1 i)))
    fun_prop
  · change Measurable (fun z : Pair n => max (1/2:ℝ) (min 2 (z.2 i)))
    fun_prop

theorem measurable_work {Ω : Type} [MeasurableSpace Ω] (y : Row n) {a : Ω → Row n}
    (ha : ∀ i, Measurable fun ω => a ω i) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable fun ω => work y (a ω) (t ω) := by
  simp only [work, marked, sum_filter]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_le (ha i) ht) measurable_const measurable_const

theorem measurable_gap (y : Row n) : Measurable (gap y) := by
  apply Finset.measurable_sup'
  intro i _
  unfold discrepancy
  exact ((measurable_work y (a := Prod.fst) (fun j => (measurable_pi_apply j).comp measurable_fst)
    (measurable_candidate i)).sub
    (measurable_work y (a := Prod.snd) (fun j => (measurable_pi_apply j).comp measurable_snd)
      (measurable_candidate i))).pow_const _

private def survive (a : Row n) (u : ℝ) := univ.filter fun i => u < a i

private def arrivalSum (y a : Row n) (u : ℝ) (σ : Mask n) :=
  ∑ i ∈ marked a u, value (small y a) σ i

private def survivalSum (y a : Row n) (u : ℝ) (σ : Mask n) :=
  ∑ i ∈ survive a u, value (large y a) σ i

private theorem split_difference (y : Row n) (z : Pair n) (σ : Mask n) {u : ℝ}
    (hu : u ∈ Set.Icc (1/2:ℝ) 2) :
    work y (mix σ z).1 u - work y (mix σ z).2 u =
       arrivalSum y z.1 u σ - arrivalSum y z.2 u σ -
       survivalSum y z.1 u σ + survivalSum y z.2 u σ := by
  simp only [work, marked, arrivalSum, survivalSum, survive, sum_filter,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hA {a : ℝ} (h : a ≤ u) : a ≤ 2 := h.trans hu.2
  have hB {a : ℝ} (h : ¬a ≤ u) : (2:ℝ)⁻¹ < a := by
    simpa using hu.1.trans_lt (lt_of_not_ge h)
  by_cases ha : z.1 i ≤ u
  · by_cases hb : z.2 i ≤ u
    · cases hσ : σ i <;> simp [mix, value, small, hσ, ha, hb, hA ha, hA hb,
        not_lt.mpr ha, not_lt.mpr hb]
    · have hb' := lt_of_not_ge hb
      cases hσ : σ i <;> by_cases hy : y i ≤ 1 <;>
        simp [mix, value, small, large, hσ, ha, hb, hA ha, (hB hb).not_ge, not_lt.mpr ha, hb',
          hy, ← not_le]
  · have ha' := lt_of_not_ge ha
    by_cases hb : z.2 i ≤ u
    · cases hσ : σ i <;> by_cases hy : y i ≤ 1 <;>
        simp [mix, value, small, large, hσ, ha, hb, (hB ha).not_ge, hA hb, ha', not_lt.mpr hb,
          hy, ← not_le]
    · have hb' := lt_of_not_ge hb
      cases hσ : σ i <;> simp [mix, value, large, hσ, ha, hb, hB ha, hB hb, ha', hb']

private theorem signed_arrivals (y a : Row n) (u : Mask n → ℝ) :
    ∑ σ, (arrivalSum y a (u σ) σ)^2 ≤
      8 * (Fintype.card (Mask n) : ℝ) * ∑ i, (small y a i)^2 := by
  refine signMaximum n (small y a) a (fun σ => marked a (u σ)) ?_
  intro σ i hi j hji
  exact mem_filter.mpr ⟨mem_univ _, hji.trans (mem_filter.mp hi).2⟩

private theorem signed_survivals (y a : Row n) (u : Mask n → ℝ) :
    ∑ σ, (survivalSum y a (u σ) σ)^2 ≤
      8 * (Fintype.card (Mask n) : ℝ) * ∑ i, (large y a i)^2 := by
  refine signMaximum n (large y a) (fun i => -a i) (fun σ => survive a (u σ)) ?_
  intro σ i hi j hji
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (neg_le_neg_iff.mp hji)⟩

private theorem square_four (a b c d : ℝ) :
    (a-b-c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a+b), sq_nonneg (c+d), sq_nonneg (a-b+c-d)]

theorem gap_sum (y : Row n) (z : Pair n) :
    ∑ σ, gap y (mix σ z) ≤
      32 * (Fintype.card (Mask n) : ℝ) * (budget y z.1 + budget y z.2) := by
  choose u hu he using fun σ => attains y (mix σ z)
  have hb : ∀ σ, gap y (mix σ z) ≤ 4 * ((arrivalSum y z.1 (u σ) σ)^2 +
      (arrivalSum y z.2 (u σ) σ)^2 + (survivalSum y z.1 (u σ) σ)^2 +
      (survivalSum y z.2 (u σ) σ)^2) := by
    intro σ
    rw [he, split_difference y z σ (hu σ)]
    exact square_four _ _ _ _
  refine (sum_le_sum (fun σ _ => hb σ)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  unfold budget
  linarith only [signed_arrivals y z.1 u, signed_arrivals y z.2 u,
    signed_survivals y z.1 u, signed_survivals y z.2 u]

end Fluctuation

end Entrance
