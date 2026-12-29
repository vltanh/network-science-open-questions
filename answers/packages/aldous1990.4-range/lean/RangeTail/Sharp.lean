module

public import RangeTail.Independent

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace RangeTail

/-- Independent uniform sampling attains the exponential range profile on the lower side.
See `prop:iid`. -/
theorem iidLowerTail (V : Type) [Fintype V] [Nonempty V] (T : ℕ) (hT : 0 < T)
    (x : ℝ) (hx : 0 ≤ x) :
    prob (wordMass (fun _ : V => 1 / Fintype.card V)
      (fun _ _ => 1 / Fintype.card V) (fun _ => False) T) (fun ω =>
      (discovered (coord V T) T ω : ℝ) ≤
        Fintype.card V * (1 - Real.exp (-(T : ℝ) / Fintype.card V)) - x) ≤
      Real.exp (-(x^2) / (2*T)) := by
  have h := iidRewardLower V Unit T hT _ (uniform_law V)
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp) x hx
  simp only [Fintype.sum_unique, one_mul, ← Nat.cast_sum, ← discovered_eq] at h
  simpa only [poissonCap_one,
    mul_one_div, neg_div, sum_const, card_univ, nsmul_eq_mul] using h

end RangeTail
