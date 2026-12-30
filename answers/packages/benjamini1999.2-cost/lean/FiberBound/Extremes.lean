module

public import FiberBound.Sum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

variable {V : Type}

/-- Equation (17) `eq:partition`.
Total piece budget for every partition of a fiber. -/
theorem partition {I : Type} (S : Finset I) (k : ℕ) (m : I → ℕ)
    (hk : 2 ≤ k) (hm : ∀ i ∈ S, 0 < m i) (ht : ∑ i ∈ S, m i = k+1) :
    ∑ i ∈ S, budget k ((k:ℝ)/(k+1)) (m i) ≤ packed k := by
  by_cases hs : S.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hs
    rw [sum_singleton] at ht ⊢
    rw [ht]
    unfold budget packed
    simp only [ite_true]
    apply le_of_eq
    field_simp
    ring
  · have hc : 2 ≤ S.card := by
      by_contra! h
      have he := card_eq_zero.mp (show S.card = 0 by omega)
      simp [he] at ht
    have hp : ∀ i ∈ S, m i ≠ k+1 := by
      intro i hi he
      have hne : (S.erase i).Nonempty := by
        rw [← card_pos, card_erase_of_mem hi]
        omega
      have hpos := sum_pos (f := m) (fun j hj => hm j (mem_erase.mp hj).2) hne
      rw [← sum_erase_add _ _ hi, he] at ht
      omega
    have hu : (0:ℝ) ≤ k/((k:ℝ)+1) := by positivity
    have hv := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ S.card by exact_mod_cast hc) hu
    calc
      _ = ∑ i ∈ S, ((k:ℝ) * m i - k/(k+1:ℝ)) := by
        exact sum_congr rfl fun i hi => by simp [budget, hp i hi]
      _ ≤ _ := by
        unfold packed
        rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ht, Nat.cast_add, Nat.cast_one,
          sum_const, nsmul_eq_mul]
        rw [← mul_div_assoc] at hv
        exact sub_le_sub le_rfl hv

/-- Equation (11) `eq:transport`.
Inversion interchanges sent and received mass. -/
theorem transport {G : Type} [Group G] (F : G → G → ℝ)
    (hi : ∀ a x y, F (a*x) (a*y) = F x y) :
    ∑' x, F 1 x = ∑' x, F x 1 := by
  rw [← (Equiv.inv G).tsum_eq (fun x => F x 1)]
  apply tsum_congr
  intro x
  simpa using (hi x⁻¹ 1 x).symm

/-- Equation (19) `eq:cuts`.
The degree contribution for a general cut fraction. -/
theorem cuts (k e : ℝ) (hk : 2 ≤ k) :
    2/(k+1) * (2/(k+1)*k^2*(1-e) + (1-2/(k+1))*k*(k+1)) =
      2*packed k/(k+1) - 4*k^2*e/(k+1)^2 := by
  have hk' : 0 < k := by linarith
  unfold packed
  field_simp
  ring

/-- Equation (20) `eq:separation`.
The threshold gap and the edge-isoperimetric constant are positive. -/
theorem separation (k : ℝ) (hk : 2 ≤ k) :
    2*single k - 2*packed k/(k+1) =
      2*k*(k-1)^2/((k+1)^2*(k^2+1)) ∧
    2*packed k/(k+1) < 2*single k ∧ 2*single k < k^2 := by
  have hk' : 0 < k := by linarith
  have hh : 0 < k-1 := by linarith
  have h : 2*single k - 2*packed k/(k+1) =
      2*k*(k-1)^2/((k+1)^2*(k^2+1)) := by
    unfold single packed
    field_simp
    ring
  refine ⟨h, sub_pos.mp (h.symm ▸ (by positivity)), ?_⟩
  unfold single
  field_simp
  nlinarith [sq_pos_of_pos hh]

end FiberBound
