module

public import Pitch.Recover

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Pitch


/-- The rounded bill gives the required one-sided relative approximation. See `lem:scale`. -/
theorem scaled {O : Type} [Fintype O] (x : O → ℝ) (r : O → ℕ)
    (L δ ε V C : ℝ) (hl : L ≤ V) (he : 0 ≤ ε)
    (hz : δ * Fintype.card O ≤ ε*L) (hx : ∑ i, x i = V)
    (hr : ∀ i, (r i : ℝ) * δ ≤ x i + δ)
    (hc : C ≤ ∑ i, (r i : ℝ) * δ) :
    C ≤ (1+ε)*V := by
  have hz' := hz.trans (mul_le_mul_of_nonneg_left hl he)
  have h := hc.trans (sum_le_sum (fun i _ => hr i))
  rw [sum_add_distrib,hx,sum_const,nsmul_eq_mul,card_univ] at h
  linarith

/-- The full saving on a subdivided star requires whole choices. See `lem:star`. -/
theorem subsetCriterion {I : Type} [Fintype I] (d z : I → ℝ) (B : ℝ)
    (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ d i)
    (hb : ∑ i, z i ≤ B) :
    B ≤ ∑ i, max (2*z i-d i) 0 ↔
      (∑ i, z i = B) ∧ ∀ i, z i = 0 ∨ z i = d i := by
  have le (i : I) : max (2*z i-d i) 0 ≤ z i := by
    exact max_le (by linarith [(hz i).2]) (hz i).1
  constructor
  · intro h
    refine ⟨le_antisymm hb (h.trans (sum_le_sum fun i _ => le i)),?_⟩
    intro i
    by_contra! hn
    have less : max (2*z i-d i) 0 < z i := by
      exact max_lt (by linarith [lt_of_le_of_ne (hz i).2 hn.2])
        (lt_of_le_of_ne (hz i).1 (Ne.symm hn.1))
    exact (not_le.mpr (sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,less⟩)) (hb.trans h)
  · rintro ⟨sum,choice⟩
    rw [← sum]
    apply sum_le_sum
    intro i _
    rcases choice i with h|h
    · rw [h]
      simp [le_of_lt (hd i)]
    · rw [h]
      exact le_trans (by linarith : d i ≤ 2*d i-d i) (le_max_left _ _)

end Pitch
