module

public import MayerRatios.EnclosureExactDelete

@[expose] public section

namespace MayerRatios.Counts.Deletion

open Filter Topology Finset
open scoped Classical
noncomputable section

variable {q : ℕ → ℝ} {a B t y h : ℝ} {N m : ℕ}

lemma balance (ha : 0 < a) (t : ℝ) (m : ℕ) :
    shortfall a t m * a = t*(a-m) := by
  rw [shortfall,mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ ha.ne']

lemma half (ha : 0 < a) (ht : 0 < t) (hn : shortfall a t N < t/2) : a/2 ≤ N := by
  have he := mul_lt_mul_of_pos_right hn ha
  rw [balance ha] at he
  apply le_of_mul_le_mul_left _ ht
  linarith only [he]

/-- A smaller positive shortfall selects larger counts at controlled deletion cost. -/
lemma interval (ha : 0 < a) (ht : 0 < t) (hy : 0 < y-2*h)
    (hn : shortfall a t N ∈ Set.Ioo (y-h) (y+h))
    (hm : shortfall a t m ∈ Set.Ioo (y-2*h) (y-h)) :
    N ≤ m ∧ m ≤ ⌊a⌋₊ ∧ 2*t*((m:ℝ)-N) ≤ 6*h*a := by
  have hmn := mul_lt_mul_of_pos_right (hm.2.trans hn.1) ha
  have hma := mul_pos (hy.trans hm.1) ha
  have hnm := mul_lt_mul_of_pos_right (sub_lt_sub hn.2 hm.1) ha
  rw [balance ha,balance ha] at hmn
  rw [balance ha] at hma
  rw [sub_mul,balance ha,balance ha] at hnm
  have h₁ : (N:ℝ) ≤ m := le_of_mul_le_mul_left (by linarith only [hmn]) ht
  exact ⟨by exact_mod_cast h₁,Nat.le_floor (le_of_mul_le_mul_left (by linarith only [hma]) ht),
    by linarith only [hnm]⟩

lemma atom_le (hw : Weights q) {F : Set ℝ} (hn : shortfall a t N ∈ F) :
    prob q t N ≤ event q a t F := by
  have hs := hw.sum a t F
  rw [← hs.tsum_eq,show prob q t N = part q a t F N by exact (ite_eq_left hn).symm]
  refine hs.summable.le_tsum N fun m _ => ?_
  rw [part]
  split
  · exact hw.prob_nonneg _ _
  exact le_rfl

/-- The mass of a shortfall interval below the target controls the target atom. -/
lemma event_le (hw : Weights q) (hd : ∀ n : ℕ, (n+1:ℝ)*q (n+1) ≤ B*a*q n)
    (ha : 0 < a) (ht : 0 < t) (hB : 2*B ≤ Real.exp t) (hy : 0 < y-2*h)
    (hN : a/2 ≤ N) (hn : shortfall a t N ∈ Set.Ioo (y-h) (y+h)) :
    event q a t (Set.Ioo (y-2*h) (y-h)) ≤ (a+1) * (Real.exp (6*h*a) * prob q t N) := by
  let G := Set.Ioo (y-2*h) (y-h)
  let r := Real.exp (6*h*a) * prob q t N
  let s := range (⌊a⌋₊+1)
  have hr : 0 ≤ r := mul_nonneg (Real.exp_pos _).le (hw.prob_nonneg _ _)
  have hp (m : ℕ) : part q a t G m ≤ r := by
    rw [part]
    split
    · rename_i hm
      obtain ⟨h₁,_,h₂⟩ := interval ha ht hy hn hm
      exact (iterate hw hd ha hB hN h₁).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr h₂) (hw.prob_nonneg _ _))
    exact hr
  have hz (m : ℕ) (hm : m ∉ s) : part q a t G m = 0 := by
    apply ite_eq_right
    exact fun h => hm (mem_range.mpr (Nat.lt_succ_of_le (interval ha ht hy hn h).2.1))
  calc
    event q a t G = ∑ m ∈ s, part q a t G m :=
      (hw.sum a t G).unique (hasSum_sum_of_ne_finset_zero hz)
    _ ≤ ∑ _m ∈ s, r := sum_le_sum fun m _ => hp m
    _ ≤ (a+1)*r := by
      simp only [s,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le ha.le) _) hr

end
end MayerRatios.Counts.Deletion
