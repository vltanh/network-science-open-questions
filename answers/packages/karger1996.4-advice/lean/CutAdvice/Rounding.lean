module

public import CutAdvice.Projection

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutAdvice

variable {V : Type} [Fintype V]

/-- Any routed amount is bounded by each separating cut. See `lem:weak`. -/
theorem crossBound (I : Type) [Fintype I] (w r : I → I → ℝ)
    (s t : I) (K : ℝ) (S : Finset I) (hi : s ∈ S) (ho : t ∉ S)
    (hs : sends w r s t K) : K ≤ cross w S := by
  obtain ⟨hr,hw,hb⟩ := hs
  have h0 : ∑ i ∈ S, ∑ j ∈ S, r i j = 0 := by
    have h : ∑ i ∈ S, ∑ j ∈ S, r i j = -∑ i ∈ S, ∑ j ∈ S, r i j := calc
      _ = ∑ i ∈ S, ∑ j ∈ S, -r j i :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => hr i j
      _ = _ := by simp only [sum_neg_distrib]; rw [sum_comm]
    linarith
  calc
    K = ∑ i ∈ S, ∑ j, r i j := by
      unfold balanced at hb
      simp [hb, sum_sub_distrib, port, hi, ho]
    _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, r i j := by
      conv_lhs => enter [2, i]; rw [← sum_add_sum_compl S (r i)]
      rw [sum_add_distrib, h0, zero_add]
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => (abs_le.mp (hw i j)).2

/-- The half-unit demand separates consecutive integral cut capacities. See `lem:half`. -/
theorem halfUnit (k c : ℤ) : (k : ℝ) - 1/2 < c ↔ k ≤ c := by
  constructor
  · intro h
    by_contra! hu
    have h' : (c : ℝ)+1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hu
    linarith
  · intro hu
    linarith [show (k : ℝ) ≤ c by exact_mod_cast hu]

/-- An integral return volume cannot improve the cost without reaching the cap. See `lem:return`. -/
theorem returnValue (k m : ℤ) (hc : -(m : ℝ) ≤ -((k : ℝ)-1/2))
    (hu : m ≤ k) : m = k := by
  have he : (k : ℝ) - 1/2 < m := by
    by_contra! hf
    have ho : m < k := by exact_mod_cast (show (m : ℝ) < k by linarith)
    linarith [show (m : ℝ)+1 ≤ k by exact_mod_cast Int.add_one_le_of_lt ho]
  exact le_antisymm hu ((halfUnit k m).mp he)

end CutAdvice
