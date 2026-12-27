module

public import SpectralMatching.Augment

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {x z : V} {n : ℕ} {A B C D L U : ℝ}

namespace Switching

theorem weighted {ι : Type} (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i ∈ s, A ≤ g i ∧ g i ≤ B) :
    A * (∑ i ∈ s, f i) ≤ ∑ i ∈ s, f i * g i ∧
      (∑ i ∈ s, f i * g i) ≤ B * (∑ i ∈ s, f i) := by
  rw [mul_comm A, sum_mul, mul_comm B, sum_mul]
  exact ⟨sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hg i hi).1 (hf i)),
    sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hg i hi).2 (hf i))⟩

theorem avoid (sym : ∀ a b, P a b = P b a) (hxz : x ≠ z) :
    ∑ σ ∈ matchings ∅ with σ x ≠ z, matchingWeight P σ =
      partition P ∅ - P x z * partition P {x,z} := by
  have h := sum_filter_add_sum_filter_not (matchings ∅) (fun σ => σ x = z) (matchingWeight P)
  have pair := partition_pair sym (notMem_empty x)
    (show z ∉ insert x (∅ : Finset V) by simp [hxz.symm])
  rw [pair, insert_comm z x ∅, add_comm] at h
  exact eq_sub_iff_add_eq.mpr h

theorem reverse_filter (hn : 2 ≤ n) (x z : V) :
    (∑ σ ∈ matchings ∅ with σ x ≠ z,
        matchingWeight P σ * bridge P σ (n-1) ∅ (σ x) z) =
      ∑ σ ∈ matchings ∅, matchingWeight P σ * bridge P σ (n-1) ∅ (σ x) z := by
  apply sum_filter_of_ne
  intro σ _ h he
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n-1 ≠ 0 by omega)
  exact h (by rw [he, hk, no_return, mul_zero])

end Switching

/-- Comparison of the two switch sums with separate forward and reverse bounds. -/
theorem switch_comparison (sym : ∀ a b, P a b = P b a) (hp : ∀ a b, 0 ≤ P a b)
    (hn : 2 ≤ n) (hxz : x ≠ z)
    (fwd : ∀ π ∈ matchings {x,z}, A ≤ bridge P π n ∅ x z ∧ bridge P π n ∅ x z ≤ B)
    (rev : ∀ σ ∈ matchings ∅, σ x ≠ z →
      C ≤ bridge P σ (n-1) ∅ (σ x) z ∧ bridge P σ (n-1) ∅ (σ x) z ≤ D) :
    A * partition P {x,z} ≤ D * (partition P ∅ - P x z * partition P {x,z}) ∧
      C * (partition P ∅ - P x z * partition P {x,z}) ≤ B * partition P {x,z} := by
  have forward := Switching.weighted (matchings {x,z}) (matchingWeight P)
    (fun π => bridge P π n ∅ x z) (matchingWeight_nonneg hp) fwd
  have backward := Switching.weighted ((matchings ∅).filter (fun σ => σ x ≠ z))
    (matchingWeight P) (fun σ => bridge P σ (n-1) ∅ (σ x) z)
    (matchingWeight_nonneg hp) (fun σ h => rev σ (mem_filter.mp h).1 (mem_filter.mp h).2)
  rw [Switching.avoid sym hxz, Switching.reverse_filter hn x z] at backward
  have h := switch_identity sym (n-1) ∅ x z
  rw [show n-1+1 = n by omega] at h
  exact ⟨forward.1.trans (h.le.trans backward.2), backward.1.trans (h.ge.trans forward.2)⟩

theorem ratio_of_comparison (hp : 0 ≤ P x z) (hz : 0 < partition P ∅)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : A * partition P {x,z} ≤ D * (partition P ∅ - P x z * partition P {x,z}) ∧
      C * (partition P ∅ - P x z * partition P {x,z}) ≤ B * partition P {x,z}) :
    C / (B + C * P x z) ≤ partition P {x,z} / partition P ∅ ∧
      partition P {x,z} / partition P ∅ ≤ D / (A + D * P x z) := by
  obtain ⟨h₁,h₂⟩ := h
  rw [mul_sub, le_sub_iff_add_le] at h₁
  rw [mul_sub, sub_le_iff_le_add] at h₂
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hB (mul_nonneg hC hp)) hz,
    div_le_div_iff₀ hz (add_pos_of_pos_of_nonneg hA (mul_nonneg hD hp))]
  constructor
  · rw [mul_comm (partition P {x,z}), add_mul, mul_assoc C]
    exact h₂
  · rw [mul_comm (partition P {x,z}), add_mul, mul_assoc D]
    exact h₁

/-- Uniform bounds on bridges between distinct orbits control every deletion ratio. -/
theorem ratio_bounds (even : Even (Fintype.card V)) (sym : ∀ a b, P a b = P b a)
    (hp : ∀ a b, 0 ≤ P a b) (hn : 2 ≤ n) (hL : 0 < L)
    (fwd : ∀ π : V → V, Function.Involutive π → ∀ a b, a ≠ b → π a ≠ b →
      L ≤ bridge P π n ∅ a b ∧ bridge P π n ∅ a b ≤ U)
    (rev : ∀ σ : V → V, Function.Involutive σ → ∀ a b, a ≠ b → σ a ≠ b →
      L ≤ bridge P σ (n-1) ∅ a b ∧ bridge P σ (n-1) ∅ a b ≤ U)
    (hxz : x ≠ z) :
    L / (U + L * P x z) ≤ partition P {x,z} / partition P ∅ ∧
      partition P {x,z} / partition P ∅ ≤ U / (L + U * P x z) := by
  have hz := partition_pos (n := n) even sym hp
    (fun π hi a b h h' => hL.trans_le (fwd π hi a b h h').1)
  obtain ⟨lo,hi⟩ := fwd id (fun _ => rfl) x z hxz hxz
  have hU := (hL.trans_le lo).trans_le hi
  apply ratio_of_comparison (hp x z) hz hL hU hL.le hU.le
  refine switch_comparison sym hp hn hxz ?_ ?_
  · intro π hπ
    obtain ⟨hi, hf⟩ := mem_matchings.mp hπ
    exact fwd π hi x z hxz (by rwa [(hf x).mpr (by simp)])
  · intro σ hσ he
    have hi := (mem_matchings.mp hσ).1
    exact rev σ hi (σ x) z he (by rwa [hi x])

end SpectralMatching
