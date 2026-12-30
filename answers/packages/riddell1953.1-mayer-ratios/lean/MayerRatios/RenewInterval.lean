module

public import MayerRatios.TestIdentity
public import MayerRatios.Activity

@[expose] public section

namespace MayerRatios.Negative

open Finset MeasureTheory
open scoped Classical
noncomputable section

private lemma normalize {u a : ℕ → ℝ} (g : ℝ) (h : Renews u a u) :
    let v := fun n => u n / g^n
    Renews v (fun i => a i / g^(i+1)) v := by
  intro v
  constructor
  · simp [v,h.1]
  intro n
  dsimp [v]
  rw [h.2,convolution,convolution,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have e : i+1+(n-i) = n+1 := by have := mem_range.mp hi; omega
  rw [div_mul_div_comm,← pow_add,e]

private lemma unroll {v a : ℕ → ℝ} (h : Renews v a v) (k m : ℕ) :
    ∑ j ∈ range m, v (k+1+j) =
      ∑ i ∈ range (k+m), a i * ∑ j ∈ range m, if i ≤ k+j then v (k+j-i) else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm (s := range (k+m))]
  refine sum_congr rfl fun j hj => ?_
  rw [show k+1+j = k+j+1 by omega,h.2,convolution]
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter]
  have eq : (range (k+m)).filter (fun i => i ≤ k+j) = range (k+j+1) := by
    ext i
    simp only [mem_filter,mem_range]
    have := mem_range.mp hj
    omega
  rw [eq]

private lemma origin_lower {v a : ℕ → ℝ} (h : Renews v a v) (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ j, 0 ≤ v j) (n m : ℕ) :
    (∑ i ∈ range m, a i) * (∑ j ∈ range n, v j) + 1 ≤ ∑ j ∈ range (n+m+1), v j := by
  have z := unroll h 0 (n+m)
  simp only [zero_add,add_comm 1] at z
  rw [sum_range_succ',h.1,z,sum_mul]
  apply add_le_add_left
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := range m)
    (range_mono (by omega)) (fun i _ _ => mul_nonneg (ha i) (sum_nonneg ?_)))
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (ha i)
    refine sum_le_sum_of_injOn (fun j => i+j) ?_ ?_ ?_ ?_
    · exact (show Function.Injective (fun j : ℕ => i+j) from fun _ _ e =>
        Nat.add_left_cancel e).injOn
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have := mem_range.mp hi
      have := mem_range.mp hk
      exact mem_range.mpr (by omega)
    · intro j _
      simp
    · intro j _ _
      split
      · apply hv
      · exact le_rfl
  · intro j _
    split
    · apply hv
    · exact le_rfl

/-- A bounded nonnegative renewal sequence forces each partial mass of its step law
to be at most one. -/
private lemma mass_le_one {v a : ℕ → ℝ} (h : Renews v a v) (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ j, 0 ≤ v j) (hc : ∀ j, v j ≤ 1) (m : ℕ) : (∑ i ∈ range m, a i) ≤ 1 := by
  let P := fun n => ∑ j ∈ range n, v j
  let p := ∑ i ∈ range m, a i
  have low (n : ℕ) : p * P n + 1 ≤ P (n+m+1) := origin_lower h ha hv n m
  have high (n : ℕ) : P (n+m+1) ≤ P n + (m+1:ℝ) := by
    unfold P
    rw [Nat.add_assoc,sum_range_add]
    have b := sum_le_sum (s := range (m+1)) fun j _ => hc (n+j)
    apply add_le_add_right
    simpa using b
  by_contra! hp
  change 1 < p at hp
  have big (k : ℕ) : ∃ n, (k:ℝ) ≤ P n := by
    induction k with
    | zero => exact ⟨0,by simp [P]⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+m+1,le_trans ?_ (low n)⟩
      rw [Nat.cast_succ]
      exact add_le_add_left (hn.trans (le_mul_of_one_le_left
        ((Nat.cast_nonneg k).trans hn) hp.le)) _
  obtain ⟨k,hk⟩ := exists_nat_gt ((m:ℝ)/(p-1))
  obtain ⟨n,hn⟩ := big k
  rw [div_lt_iff₀ (sub_pos.mpr hp)] at hk
  linarith only [low n,high n,hk,mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hp.le)]

private lemma shift_bound {v a : ℕ → ℝ} (h : Renews v a v) (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ j, 0 ≤ v j) (hc : ∀ j, v j ≤ 1) (k m : ℕ) :
    ∑ j ∈ range m, v (k+j) ≤ ∑ j ∈ range m, v j := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [unroll h]
      refine le_trans ?_ (mul_le_of_le_one_left
        (sum_nonneg (fun j _ => hv j)) (mass_le_one h ha hv hc (k+m)))
      rw [sum_mul]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i)
      by_cases hi : i ≤ k
      · apply le_trans _ (ih (k-i) (by omega))
        refine sum_le_sum fun j _ => ?_
        rw [ite_eq_left (by omega),show k+j-i = k-i+j by omega]
      rw [← sum_filter]
      refine sum_le_sum_of_injOn (fun j => k+j-i) ?_ ?_ (fun _ _ => le_rfl) (fun j _ _ => hv j)
      · intro j hj l hl he
        have := (mem_filter.mp hj).2
        have := (mem_filter.mp hl).2
        change k+j-i = k+l-i at he
        omega
      · intro j hj
        obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
        have := mem_range.mp (mem_filter.mp hl).1
        exact mem_range.mpr (by omega)

/-- The renewal yields a comparison of every interval with the interval at the origin. -/
theorem renewalIntervals
    (hRenew : ∀ {d : ℕ} {f g : Space d → ℝ}, Repulsive f → Gate g →
      ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧ A 0 = (∫ x, f x * g x) / mass f ∧
        Renews (gated f g) A (rooted f))
    {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (k m : ℕ) :
    let v := fun n => rooted f n / growth f ^ n
    ∑ j ∈ Finset.range m, v (k+j) ≤ ∑ j ∈ Finset.range m, v j := by
  obtain ⟨a,ha,_,h⟩ := hRenew hf Test.unit_gate
  rw [Test.gated_one f] at h
  have hg : 0 < growth f := Real.exp_pos _
  have hu := (growthBounds hd hf).2.2.1
  exact shift_bound (normalize (growth f) h)
    (fun i => div_nonneg (ha i) (pow_pos hg _).le)
    (fun i => div_nonneg (zero_le_one.trans (hu i).1) (pow_pos hg _).le)
    (fun i => (div_le_one (pow_pos hg i)).mpr (hu i).2) k m

end
end MayerRatios.Negative
