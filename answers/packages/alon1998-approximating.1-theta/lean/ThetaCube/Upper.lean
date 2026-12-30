module

public import ThetaCube.Cubic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaCube



/-- Pairwise averaging separates the diagonal and open neighborhoods. See `lem:split`. -/
theorem split {V : Type} (M : V → V → ℝ) (a : V → ℝ) (S : Finset V) (k : ℕ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hm : ∀ i j, M i j = M j i)
    (hd : ∀ i, M i i = 1) :
    (∑ i ∈ S, ∑ j ∈ S, a i^(k+1) * a j^(k+1) * |M i j|) ≤
    ∑ i ∈ S, a i^(k+2) * (a i^k + ∑ j ∈ nbr M S i, a j^k * |M i j|) := by
  have hr (i : V) (hi : i ∈ S) :
      a i^k + (∑ j ∈ nbr M S i, a j^k * |M i j|) = ∑ j ∈ S, a j^k * |M i j| := by
    rw [← Finset.add_sum_erase S _ hi]
    simp only [hd,abs_one,mul_one]
    congr 1
    unfold nbr
    rw [sum_filter]
    conv_rhs => rw [show S.erase i = S.filter (fun j => i ≠ j) from by
      ext j;simp [ne_comm,and_comm],sum_filter]
    refine sum_congr rfl fun j hj => ?_
    by_cases h : M i j = 0 <;> simp [h]
  let f (i j : V) := a i^(k+2) * (a j^k * |M i j|)
  have hA (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S) :
      a i^(k+1) * a j^(k+1) * |M i j| ≤ (f i j + f j i)/2 := by
    have h : 0 ≤ a i^k * a j^k * |M i j| :=
      mul_nonneg (mul_nonneg (pow_nonneg (ha _ hi) _) (pow_nonneg (ha _ hj) _)) (abs_nonneg _)
    unfold f
    rw [hm j i]
    apply sub_nonneg.mp
    convert div_nonneg (mul_nonneg h (sq_nonneg (a i-a j))) (show (0:ℝ) ≤ 2 by norm_num)
      using 1
    ring
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => hA i hi j hj).trans ?_
  have hR : (∑ i ∈ S, a i^(k+2) * (a i^k + ∑ j ∈ nbr M S i, a j^k * |M i j|)) =
      ∑ i ∈ S, ∑ j ∈ S, f i j := by
    apply sum_congr rfl
    intro i hi
    rw [hr i hi, Finset.mul_sum]
  rw [hR]
  simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  exact le_of_eq (by ring)

/-- A triangle-free mixed moment estimate propagates through the neighborhoods. See `thm:propagate`. -/
theorem propagate {V : Type} (M : V → V → ℝ) (a : V → ℝ) (S : Finset V)
    (d B : ℝ) (hd : 0 ≤ d) (hb : 0 ≤ B) (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ d)
    (hm : ∀ i j, M i j = M j i) (hu : ∀ i, M i i = 1)
    (hP : ∀ (T : Finset V), T ⊆ S → ∀ k : ℕ,
      (∑ i ∈ T, a i^(k+2))^2 ≤ ∑ i ∈ T, ∑ j ∈ T, a i^(k+1) * a j^(k+1) * |M i j|)
    (hQ : ∀ (T : Finset V), T ⊆ S → ∀ (k : ℕ) (v : V),
      (∑ i ∈ T, a i^(k+1) * |M v i|)^2 ≤
        ∑ i ∈ T, ∑ j ∈ T, a i^(k+1) * a j^(k+1) * |M i j|)
    (h3 : ∀ T ⊆ S, free M 3 T → ∀ v ∈ S, (∑ i ∈ T, a i^2 * |M v i|) ≤ B)
    (l : ℕ) (hf : free M (l+4) S) :
    (∑ i ∈ S, a i^(l+4)) ≤ B + deficit d (l+1) := by
  have hn (l : ℕ) : 0 ≤ B + deficit d l :=
    add_nonneg hb (sum_nonneg fun i _ => pow_nonneg hd _)
  have hX (l : ℕ) (T : Finset V) (hT : T ⊆ S)
      (hnbr : ∀ i ∈ T,
        (∑ j ∈ nbr M T i, a j^(l+2)*|M i j|) ≤ B + deficit d l) :
      (∑ i ∈ T, a i^(l+4)) ≤ B + deficit d (l+1) ∧
      (∀ v ∈ S, (∑ i ∈ T, a i^(l+3) * |M v i|) ≤ B + deficit d (l+1)) := by
    have hD : (∑ i ∈ T, ∑ j ∈ T, a i^(l+3) * a j^(l+3) * |M i j|) ≤
        (∑ i ∈ T, a i^(l+4)) * (B + deficit d (l+1)) := by
      apply (split M a T (l+2) (fun i hi => (ha i (hT hi)).1) hm hu).trans
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hx,hy⟩ := ha i (hT hi)
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx _)
      have hh := hnbr i hi
      have ht : deficit d (l+1) = deficit d l + d^(l+2) := sum_range_succ _ l
      rw [ht]
      linarith [pow_le_pow_left₀ hx hy (l+2)]
    have hr := hn (l+1)
    have hl := (hP T hT (l+2)).trans hD
    have hp : (∑ i ∈ T, a i^(l+4)) ≤ B + deficit d (l+1) := by
      by_contra! hc
      nlinarith
    refine ⟨hp, fun v _ => ?_⟩
    have hv := ((hQ T hT (l+2) v).trans hD).trans (mul_le_mul_of_nonneg_right hp hr)
    nlinarith
  have hA (l : ℕ) : ∀ T ⊆ S, free M (l+3) T →
      ∀ v ∈ S, (∑ i ∈ T, a i^(l+2) * |M v i|) ≤ B + deficit d l := by
    induction l with
    | zero =>
      simpa [deficit] using h3
    | succ l ih =>
      intro T hT hfT
      exact (hX l T hT fun i hi =>
        ih (nbr M T i) (Subset.trans (filter_subset _ _) hT) (hfT i hi) i (hT hi)).2
  exact (hX l S (Subset.refl _) fun i hi =>
    hA l (nbr M S i) (filter_subset _ _) (hf i hi) i hi).1

/-- A constant negative certificate on the permitted support bounds the theta objective. See `lem:cert`. -/
theorem hexagon {V : Type} [Fintype V] (X E : V → V → ℝ) (s : ℝ)
    (hs : 0 < s) (ht : (∑ i, X i i) = 1)
    (hd : ∀ i, E i i = 1)
    (he : ∀ i j, i ≠ j → X i j ≠ 0 → E i j = -1/s)
    (hp : 0 ≤ ∑ i, ∑ j, X i j * E i j) :
    (∑ i, ∑ j, X i j) ≤ 1+s := by
  have hh (i j : V) : s * (X i j * E i j) =
      (if j = i then (1+s)*X i i else 0) - X i j := by
    by_cases h : j = i
    · subst j; rw [hd,ite_eq_left rfl]; ring
    rw [ite_eq_right h]
    by_cases h0 : X i j = 0
    · simp [h0]
    rw [he _ _ (Ne.symm h) h0]
    field_simp
    ring
  have hl := mul_nonneg hs.le hp
  simp only [Finset.mul_sum,hh,sum_sub_distrib] at hl
  simp at hl
  rw [← Finset.mul_sum,ht] at hl
  linarith

end ThetaCube
