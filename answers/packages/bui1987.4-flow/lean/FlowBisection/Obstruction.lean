module

public import FlowBisection.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FlowBisection



/-- Full balls cannot meet both necessary conditions. See `thm:noRadius`. -/
theorem noRadius {V : Type} (D : V → V → ℕ) (d b : ℕ)
    (hg : Geodesic D) (hD : ∀ u v, D u v ≤ 4)
    (hw : d*(d+1) < b) (r : ℕ) : ¬ Necessary D d b r := by
  rintro ⟨⟨u, v, _, C, hu, hv⟩, a, F, ha, hF, hf⟩
  by_cases hr : r ≤ 1
  · have hsmall := Nat.mul_le_mul_left ((d+1)*d) (ha hr)
    rw [mul_assoc (d+1) d (d+1)] at hsmall
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hw (Nat.succ_pos d)))
      (hf.trans (hF.trans hsmall))
  obtain ⟨z, hz, hz'⟩ := hg u v (min r (D u v)) (min_le_right _ _)
  have h := hD u v
  exact hv z (by omega) (hu z (by omega))

/-- The power family gives the strict width obstruction. See `thm:powers`. -/
theorem powerFamily {V : Type} (D : V → V → ℕ) (m : ℕ)
    (hm : 2 ≤ m) (hg : Geodesic D) (hD : ∀ u v, D u v ≤ 4)
    (r : ℕ) : ¬ Necessary D (m^4) (m^9) r := by
  apply noRadius D (m^4) (m^9) hg hD _ r
  have h : 1 < m^4 := one_lt_pow₀ (by omega : 1 < m) (by decide)
  have he : m^9 = m^4*(m*m^4) := by ring
  rw [he]
  apply Nat.mul_lt_mul_of_pos_left _ (by omega)
  have := Nat.mul_le_mul_right (m^4) hm
  omega

/-- Reachable layers of a switching relation grow geometrically. See `lem:hist`. -/
theorem histories (C : ℕ → ℕ) (A B : ℕ) (hB : 0 < B)
    (h : 2*B ≤ A) (k : ℕ)
    (hs : ∀ i, i < k → A*C i ≤ B*C (i+1)) : 2^k * C 0 ≤ C k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : 2*C k ≤ C (k+1) := by
      apply Nat.le_of_mul_le_mul_left _ hB
      rw [← mul_assoc, Nat.mul_comm B]
      exact (Nat.mul_le_mul_right (C k) h).trans (hs k (by omega))
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left 2 (ih fun i hi => hs i (by omega))).trans hh

/-- Projection from a marked split does not increase the failure fraction. See `lem:proj`. -/
theorem projection (good bad tied : ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (hp : 0 ≤ good) (ht : 0 ≤ tied) (hb : tied ≤ bad)
    (hs : bad ≤ ε*(good+bad)) : tied ≤ ε*(good+tied) := by
  by_cases h : ε ≤ 1
  · have hzero := mul_nonneg he ht
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (add_nonneg hp ht)]

end FlowBisection
