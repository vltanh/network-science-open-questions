module

public import SphereContributions.ColourDefs

/-! Uniform forbidden-color estimates for geometric sampling. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {k m : ℕ} {q : ℝ}

private theorem geometric_head {k : ℕ} (q : ℝ) :
    ∑ i ∈ range k, (1-q)*q^i = 1-q^k := by
  rw [← mul_sum]
  linarith [mul_geom_sum q k]

theorem palette_nonneg (k m : ℕ) (hq : 0 ≤ q) (hQ : q ≤ 1) (i : Fin (k+m)) :
    0 ≤ palette k m q i := by
  unfold palette
  split
  · exact mul_nonneg (sub_nonneg.mpr hQ) (pow_nonneg hq _)
  · positivity

theorem palette_sum (k : ℕ) (hm : 0 < m) (q : ℝ) :
    ∑ i, palette k m q i = 1 := by
  let f (j : ℕ) := if j < k then (1-q)*q^j else q^k/m
  change (∑ i : Fin (k+m), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range, sum_range_add]
  rw [sum_congr (rfl : range k = range k)
    (g := fun i => (1-q)*q^i) (fun i hi => ite_eq_left (mem_range.mp hi)), geometric_head]
  rw [sum_congr (rfl : range m = range m)
    (f := fun i => f (k+i)) (g := fun _ => q^k/m)
    (fun i _ => ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))), sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

private theorem palette_prefix {s : ℕ} (hs : s ≤ k) (m : ℕ) (q : ℝ) :
    ∑ i ∈ univ.filter (fun i : Fin (k+m) => i.val < s), palette k m q i = 1-q^s := by
  rw [sum_filter]
  let f (j : ℕ) := if j < s then (if j < k then (1-q)*q^j else q^k/m) else 0
  change (∑ i : Fin (k+m), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  rw [← sum_subset (s₁ := range s) (s₂ := range (k+m)) (f := f)
    (range_mono (by omega)) (fun i _ hi => ite_eq_right (fun ht => hi (mem_range.mpr ht)))]
  rw [sum_congr (rfl : range s = range s) (g := fun i => (1-q)*q^i)
    (fun i hi => by
      have hb := mem_range.mp hi
      simp [f,hb,hb.trans_le hs]), geometric_head]

private theorem prefix_size {s : ℕ} (hs : s ≤ k) (m : ℕ) :
    #(univ.filter (fun i : Fin (k+m) => i.val < s)) = s := by
  refine Eq.trans ?_ (card_range s)
  apply card_bij (fun i _ => i.val)
  · exact fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    have lt := mem_range.mp hi
    exact ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩

/-- Among forbidden sets up to size k the initial segment has the greatest mass. -/
theorem palette_avoid (hq : 0 ≤ q) (hQ : q ≤ 1) (hm : 1 ≤ (m:ℝ)*(1-q))
    (F : Finset (Fin (k+m))) (hs : #F ≤ k) :
    q^#F ≤ ∑ i, if i ∉ F then palette k m q i else 0 := by
  have hm' : 0 < m := by
    by_contra! he
    have hh : m = 0 := by omega
    norm_num [hh] at hm
  let A := univ.filter (fun i : Fin (k+m) => i.val < #F)
  let w := palette k m q
  let d := (1-q)*q^#F
  have high (i : Fin (k+m)) (hi : i ∈ A) : d ≤ w i := by
    obtain hl := (mem_filter.mp hi).2
    unfold w d palette
    rw [ite_eq_left (hl.trans_le hs)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hQ hl.le) (sub_nonneg.mpr hQ)
  have low (i : Fin (k+m)) (hi : i ∉ A) : w i ≤ d := by
    have hl : #F ≤ i.val := le_of_not_gt (fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩))
    unfold w d palette
    split
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hQ hl) (sub_nonneg.mpr hQ)
    · rw [div_le_iff₀ (by positivity : 0 < (m:ℝ))]
      have hp := pow_le_pow_of_le_one hq hQ hs
      nlinarith [mul_le_mul_of_nonneg_right hm (pow_nonneg hq #F)]
  have htop : ∑ i ∈ F, w i ≤ ∑ i ∈ A, w i := by
    calc
      _ ≤ ∑ i ∈ F, (max (w i - d) 0 + d) := by
        apply sum_le_sum
        intro i _
        linarith [le_max_left (w i - d) 0]
      _ = (∑ i ∈ F, max (w i - d) 0) + #F*d := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      _ ≤ (∑ i, max (w i - d) 0) + #A*d := by
        rw [show #A = #F from prefix_size hs m]
        exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => le_max_right _ _)) _
      _ = ∑ i ∈ A, w i := by
        rw [← sum_subset (subset_univ A) (f := fun i => max (w i - d) 0)
          (fun i _ hi => max_eq_right (sub_nonpos.mpr (low i hi)))]
        rw [sum_congr (rfl : A = A) (g := fun i => w i - d)
          (fun i hi => max_eq_left (sub_nonneg.mpr (high i hi))),
          sum_sub_distrib, sum_const, nsmul_eq_mul, sub_add_cancel]
  rw [show ∑ i ∈ A, w i = 1 - q ^ #F from palette_prefix hs m q] at htop
  have tot : (∑ i, if i ∉ F then w i else 0) + (∑ i ∈ F, w i) = 1 := by
    rw [← palette_sum k hm' q]
    have hf : (∑ i ∈ F, w i) = ∑ i, if i ∈ F then w i else 0 := by
      rw [← sum_filter]
      simp
    rw [hf, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ F <;> simp [hi, w]
  change q^#F ≤ ∑ i, if i ∉ F then w i else 0
  linarith

end

end SphereContributions
