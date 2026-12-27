module

public import SpectralMatching.SwitchScale
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

open Finset

namespace SpectralMatching

variable {V : Type} [Fintype V] [DecidableEq V]
variable {P W : V → V → ℝ} {A B d β L U : ℝ} {n : ℕ}

/-- Each near-perfect matching has a unique unordered pair of unmatched vertices. -/
noncomputable def nearWeight (P : V → V → ℝ) : ℝ :=
  ∑ F ∈ powersetCard 2 univ, partition P F

theorem near_scalar (scale : ∀ i j, W i j = d * P i j) (hd : d ≠ 0) :
    nearWeight P / partition P ∅ = d * (nearWeight W / partition W ∅) := by
  unfold nearWeight
  rw [sum_div, sum_div, mul_sum]
  exact sum_congr rfl fun _ hF => deletion_scalar scale hd (mem_powersetCard.mp hF).2

theorem near_bounds (pairs : ∀ x z, x ≠ z →
    A ≤ partition P {x,z} / partition P ∅ ∧ partition P {x,z} / partition P ∅ ≤ B) :
    ((Fintype.card V).choose 2 : ℝ) * A ≤ nearWeight P / partition P ∅ ∧
      nearWeight P / partition P ∅ ≤ ((Fintype.card V).choose 2 : ℝ) * B := by
  let S := powersetCard 2 (univ : Finset V)
  have coeff (t : ℝ) : (∑ _F ∈ S, t) = ((Fintype.card V).choose 2 : ℝ) * t := by
    rw [sum_const, nsmul_eq_mul]
    simp [S]
  have bounds (F : Finset V) (h : F ∈ S) :
      A ≤ partition P F / partition P ∅ ∧ partition P F / partition P ∅ ≤ B := by
    obtain ⟨x,z,hxz,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp h).2
    exact pairs x z hxz
  rw [← coeff A, ← coeff B, nearWeight, sum_div]
  exact ⟨sum_le_sum (fun F h => (bounds F h).1), sum_le_sum (fun F h => (bounds F h).2)⟩

/-- Conversion to edge weights W = d P, including the unweighted regular case. -/
theorem near_switch_bounds (even : Even (Fintype.card V)) (sym : ∀ a b, P a b = P b a)
    (hp : ∀ a b, 0 ≤ P a b) (cap : ∀ a b, P a b ≤ β)
    (scale : ∀ a b, W a b = d * P a b) (hd : 0 < d)
    (hn : 2 ≤ n) (hL : 0 < L)
    (fwd : ∀ π : V → V, Function.Involutive π → ∀ a b, a ≠ b → π a ≠ b →
      L ≤ bridge P π n ∅ a b ∧ bridge P π n ∅ a b ≤ U)
    (rev : ∀ σ : V → V, Function.Involutive σ → ∀ a b, a ≠ b → σ a ≠ b →
      L ≤ bridge P σ (n-1) ∅ a b ∧ bridge P σ (n-1) ∅ a b ≤ U) :
    ((Fintype.card V).choose 2 : ℝ) * (L / (U + L * β)) / d ≤ nearWeight W / partition W ∅ ∧
      nearWeight W / partition W ∅ ≤ ((Fintype.card V).choose 2 : ℝ) * (U / L) / d := by
  rw [div_le_iff₀ hd, le_div_iff₀ hd, mul_comm _ d, ← near_scalar scale hd.ne']
  apply near_bounds
  intro x z hxz
  have b := ratio_bounds even sym hp hn hL fwd rev hxz
  obtain ⟨lo,hi⟩ := fwd id (fun _ => rfl) x z hxz hxz
  have hU := (hL.trans_le lo).trans_le hi
  exact ⟨(div_le_div_of_nonneg_left hL.le
      (add_pos_of_pos_of_nonneg hU (mul_nonneg hL.le (hp x z)))
      (add_le_add_right (mul_le_mul_of_nonneg_left (cap x z) hL.le) U)).trans b.1,
    b.2.trans (div_le_div_of_nonneg_left hU.le hL
      (le_add_of_nonneg_right (mul_nonneg hU.le (hp x z))))⟩

end SpectralMatching
