module

public import SparseColours.TetraChance

/-! A uniform lower bound for sparse failure via repeated four-clique planting. -/

@[expose] public section

open Filter
open scoped Classical
noncomputable section

namespace SparseColours
open Occ

namespace Tetra

private theorem fixed_length {V : Type} [Fintype V] {u B : ℕ} (hn : 12 ≤ Fintype.card V)
    (hsize : 8 * penalty 1 ≤ (Fintype.card V:ℝ)) (hB : 0 < B) (hu : 1 ≤ u)
    (ht : 128*(Fintype.card V/B + 6*u) ≤ Fintype.card V)
    (hL : Fintype.card V/B + 6*u ≤ lengthAll V) :
    (initialMass * scale B / ((Fintype.card V:ℝ)^2*u))^u ≤
      failureProb V 3 (u-1) (Fintype.card V/B + 6*u) := by
  have hp := scale_pos hB
  have h := pow_le_pow_of_le_one initial_pos.le initial_le hu
  rw [pow_one] at h
  rw [mul_div_assoc,mul_pow]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  exact (iterate hn hsize hB ht le_rfl).trans (chance_le_failure (by omega) hL hu)

private theorem length_bounds {a : ℝ} (ha : 0 < a) {n m B u : ℕ}
    (hB : 256 ≤ B) (hB' : 2/a ≤ B)
    (hu : (u:ℝ) ≤ 1/(6*B)*n) (hm : a*n ≤ m) :
    128*(n/B + 6*u) ≤ n ∧ n/B + 6*u ≤ m := by
  have hb : 0 < B := by omega
  have h₁ : B*(6*u) ≤ n := by
    rw [one_div,le_inv_mul_iff₀ (by positivity)] at hu
    have he : (B:ℝ)*(6*u) ≤ n := by linarith only [hu]
    exact_mod_cast he
  have h₂ : B*(n/B + 6*u) ≤ 2*n := by
    rw [Nat.mul_add]
    have := Nat.mul_div_le n B
    omega
  have h₃ : 2*n ≤ B*m := by
    have he := (div_le_iff₀ ha).mp hB'
    have h : 2*(n:ℝ) ≤ B*m := by
      linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg B)]
    exact_mod_cast h
  refine ⟨?_,Nat.le_of_mul_le_mul_left (h₂.trans h₃) hb⟩
  have := (Nat.mul_le_mul_right _ hB).trans h₂
  omega

end Tetra

/-- The four-clique estimate `eq:costcliques` of Theorem `thm:deviation`. -/
theorem clique_deviation {a : ℝ} (ha : 0 < a) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u m : ℕ, 1 ≤ u → (u:ℝ) ≤ δ*n → a*n ≤ m → m ≤ n.choose 2 →
        (c / ((n:ℝ)^2*u))^u ≤ failureProb (Fin n) 3 (u-1) m := by
  obtain ⟨B,hb⟩ := exists_nat_gt (max 256 (2/a))
  have hB : 256 ≤ B := by exact_mod_cast (le_max_left _ _).trans hb.le
  have hB' : 2/a ≤ B := (le_max_right _ _).trans hb.le
  have hpos : 0 < B := by omega
  obtain ⟨N,hN⟩ := exists_nat_gt (8 * penalty 1)
  refine ⟨Tetra.initialMass * Tetra.scale B,1/(6*B),
    mul_pos Tetra.initial_pos (Tetra.scale_pos hpos),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 12] with n hn hn'
  intro u m hu hs hm hL
  obtain ⟨ht,hl⟩ := Tetra.length_bounds ha hB hB' hs hm
  have hsize : 8 * penalty 1 ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast hn)
  refine le_trans ?_ (failure_mono 3 (Fin n) (u-1) hl)
  simpa only [Fintype.card_fin] using Tetra.fixed_length (V:=Fin n) (by simpa)
    (by simpa using hsize) hpos hu (by simpa using ht)
    (by simpa [lengthAll] using hl.trans hL)

end SparseColours
