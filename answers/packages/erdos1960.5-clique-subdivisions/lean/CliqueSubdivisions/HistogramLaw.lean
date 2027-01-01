module

public import CliqueSubdivisions.HistogramCount
public import CliqueSubdivisions.HistogramMode

@[expose] public section

namespace CliqueSubdivisions.Histogram

open Finset
open scoped BigOperators Classical

noncomputable section

variable {s R u : ℕ}

def number (y : Fin R → ℕ) := ∑ i, y i
def extra (y : Fin R → ℕ) := ∑ i, (i.val+1) * y i
def surplus (y : Fin R → ℕ) := ∑ i, (i.val+2) * y i

lemma extra_add_number (y : Fin R → ℕ) : extra y + number y = surplus y := by
  rw [extra, number, surplus, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

def extend (k : ℕ) (y : Fin R → ℕ) : Fin (R+1) → ℕ := Fin.cons k y

lemma extend_sum (k : ℕ) (y : Fin R → ℕ) : ∑ i, extend k y i = k + ∑ i, y i := by
  simp only [extend, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma counts_split (x : Fin s → Fin (R+1)) (k : ℕ) (y : Fin R → ℕ) :
    counts x = extend k y ↔ counts x 0 = k ∧ (fun i : Fin R => counts x i.succ) = y := by
  unfold extend
  constructor
  · intro h
    rw [h]
    simp [Fin.cons_zero, Fin.cons_succ]
  · rintro ⟨h, rfl⟩
    funext i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero, h]
    | succ j => rw [Fin.cons_succ]

private lemma high_total (x : Fin s → Fin (R+2)) :
    counts x 0 + (counts x (0 : Fin (R+1)).succ + number (highCounts x)) = s := by
  have h := counts_sum x
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  exact h

private lemma high_surplus (x : Fin s → Fin (R+2)) :
    counts x (0 : Fin (R+1)).succ + surplus (highCounts x) = ∑ j, (x j).val := by
  have h := counts_surplus x
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, Fin.val_succ, zero_mul, zero_add, one_mul] at h
  exact h

/-- The low counts are forced by the number of sites and the total surplus. -/
def completion (s u : ℕ) (y : Fin R → ℕ) : Fin (R+2) → ℕ :=
  extend (s-u+extra y) (extend (u-surplus y) y)

lemma completion_sum (hu : u ≤ s) {y : Fin R → ℕ} (hy : surplus y ≤ u) :
    ∑ i, completion s u y i = s := by
  rw [completion, extend_sum, extend_sum]
  change s-u+extra y + (u-surplus y + number y) = _
  have h := extra_add_number y
  omega

private lemma completion_iff (hu : u ≤ s) {y : Fin R → ℕ} (hy : surplus y ≤ u)
    (x : Fin s → Fin (R+2)) :
    counts x = completion s u y ↔ (∑ j, (x j).val) = u ∧ highCounts x = y := by
  have h₁ := high_total x
  have h₂ := high_surplus x
  have h₃ := extra_add_number y
  rw [completion, counts_split]
  have htail : (fun i : Fin (R+1) => counts x i.succ) = extend (u-surplus y) y ↔
      counts x (0 : Fin (R+1)).succ = u-surplus y ∧ highCounts x = y := by
    constructor
    · intro h
      have he := congrFun h 0
      simp only [extend, Fin.cons_zero] at he
      refine ⟨he, ?_⟩
      funext j
      have hj := congrFun h j.succ
      simp only [extend, Fin.cons_succ] at hj
      exact hj
    · rintro ⟨he, rfl⟩
      funext i
      cases i using Fin.cases with
      | zero => rw [extend, Fin.cons_zero, he]
      | succ j => rw [extend, Fin.cons_succ]; rfl
  rw [htail]
  constructor
  · rintro ⟨_, h, rfl⟩
    exact ⟨by omega, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨by omega, by omega, rfl⟩

def rawMass (s R u : ℕ) (y : Fin R → ℕ) :=
  ∑ x : Fin s → Fin (R+2), if (∑ j, (x j).val) = u ∧ highCounts x = y
    then ∏ j, coeff (x j).val else 0

private lemma raw_sum (s R u : ℕ) : HasSum (rawMass s R u) (weight s R u) := by
  unfold rawMass weight
  apply hasSum_sum
  intro x _
  by_cases hx : (∑ j, (x j).val) = u
  · simpa only [hx, ite_true, true_and] using
      hasSum_ite_eq' (highCounts x) (∏ j, coeff (x j).val)
  simp [hx]

lemma raw_nonneg (s R u : ℕ) (y : Fin R → ℕ) : 0 ≤ rawMass s R u y := by
  apply sum_nonneg
  intro x _
  split
  · exact prod_nonneg fun _ _ => by unfold coeff; positivity
  exact le_rfl

lemma weight_pos (R : ℕ) (hu : u ≤ s) : 0 < weight s R u := by
  have hy : surplus (0 : Fin R → ℕ) ≤ u := by simp [surplus]
  have h : 0 < rawMass s R u 0 := by
    have he : rawMass s R u 0 =
        classMass s (fun i : Fin (R+2) => coeff i.val) (completion s u (0 : Fin R → ℕ)) := by
      unfold rawMass classMass
      simp only [completion_iff hu hy]
    rw [he, class_formula _ _ _ (completion_sum hu hy)]
    exact mul_pos (by positivity) (prod_pos fun _ _ => by unfold coeff; positivity)
  rw [← (raw_sum s R u).tsum_eq]
  exact (raw_sum s R u).summable.tsum_pos (raw_nonneg s R u) 0 h

lemma conditioned_sum (R : ℕ) (hu : u ≤ s) : HasSum (conditionedMass s R u) 1 := by
  have h := (raw_sum s R u).div_const (weight s R u)
  rw [div_self (weight_pos R hu).ne'] at h
  exact h

lemma conditioned_nonneg (R : ℕ) (hu : u ≤ s) (y : Fin R → ℕ) :
    0 ≤ conditionedMass s R u y := div_nonneg (raw_nonneg s R u y) (weight_pos R hu).le

def tilted (R : ℕ) (α z : ℝ) (j : Fin (R+2)) := α * coeff j.val * z^j.val

private lemma labelled_tilt (α z : ℝ) (hu : u ≤ s) {y : Fin R → ℕ} (hy : surplus y ≤ u) :
    classMass s (tilted R α z) (completion s u y) = α^s * z^u * rawMass s R u y := by
  rw [classMass, rawMass, mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [completion_iff hu hy]
  split
  · rename_i h
    simp only [tilted, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_pow_eq_pow_sum, h.1]
    ring
  · exact (mul_zero _).symm

private lemma completion_pois (s u : ℕ) (α z : ℝ) (y : Fin R → ℕ) :
    poissonVector (tilted R α z) (completion s u y) =
      poissonAtom α (s-u+extra y) * (poissonAtom (α*z/3) (u-surplus y) *
        poissonVector (tiltRates R α z) y) := by
  have he₀ : tilted R α z 0 = α := by norm_num [tilted, coeff, Nat.factorial]
  have he₁ : tilted R α z (0 : Fin (R+1)).succ = α*z/3 := by
    norm_num [tilted, coeff, Nat.factorial]
    ring
  rw [poissonVector, Fin.prod_univ_succ, Fin.prod_univ_succ, he₀, he₁]
  simp only [completion, extend, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- Exact joint Poisson mass at the two forced low counts. -/
lemma completion_law (α z : ℝ) (hu : u ≤ s) (y : Fin R → ℕ) :
    Real.exp (-(∑ j, tilted R α z j)) * (α^s * z^u * rawMass s R u y) =
      if surplus y ≤ u then
        s.factorial * (poissonAtom α (s-u+extra y) * (poissonAtom (α*z/3) (u-surplus y) *
          poissonVector (tiltRates R α z) y))
      else 0 := by
  split
  · rename_i h
    rw [← labelled_tilt α z hu h, class_product _ _ _ (completion_sum hu h), completion_pois]
  · rename_i h
    have hz : rawMass s R u y = 0 := by
      apply sum_eq_zero
      intro x _
      refine ite_eq_right ?_
      rintro ⟨he,rfl⟩
      have hx := high_surplus x
      omega
    rw [hz, mul_zero, mul_zero]

end

end CliqueSubdivisions.Histogram
