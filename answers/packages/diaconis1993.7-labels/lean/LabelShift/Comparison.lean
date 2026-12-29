module

public import LabelShift.Rank

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LabelShift

variable {V : Type}

/-- Ordered lower comparison including the local shift and mass. See `thm:lower`. -/
theorem lower {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (H K S N D : V → ℝ) (a v b z : ℝ) (i j k : ℕ)
    (ha : 0 ≤ a) (hd : ∀ x, x ≠ 0 → 0 < D x)
    (hh : ∀ x, a * K x ≤ H x)
    (hi : Level K N i v) (hj : Level (scaled S N (a*v)) D j b)
    (hk : Level (H + S) D k z) (h : i + j ≤ k) : b ≤ z := by
  obtain ⟨U, hu, lu⟩ := hi.high
  obtain ⟨W, hw, lw⟩ := hj.high
  obtain ⟨Y, hy, ly⟩ := hk.low
  obtain ⟨x, hx, h₁, h₂, hn⟩ := meet U W Y (by omega)
  have le : a * (v*N x) ≤ H x :=
    (mul_le_mul_of_nonneg_left (lu x hx) ha).trans (hh x)
  have h₃ := lw x h₁
  have h₄ := ly x h₂
  simp only [scaled, Pi.add_apply] at h₃ h₄
  apply le_of_mul_le_mul_right _ (hd x hn)
  linarith only [le, h₃, h₄]

/-- Ordered upper comparison including the local shift and mass. See `thm:upper`. -/
theorem upper {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (H K S N D : V → ℝ) (a v b z : ℝ) (i j k : ℕ)
    (ha : 0 ≤ a) (hd : ∀ x, x ≠ 0 → 0 < D x)
    (hh : ∀ x, H x ≤ a * K x)
    (hi : Level K N i v) (hj : Level (scaled S N (a*v)) D j b)
    (hk : Level (H + S) D k z) (h : k + Module.finrank ℝ V ≤ i + j + 1) : z ≤ b := by
  obtain ⟨U, hu, lu⟩ := hi.low
  obtain ⟨W, hw, lw⟩ := hj.low
  obtain ⟨Y, hy, ly⟩ := hk.high
  obtain ⟨x, hx, h₁, h₂, hn⟩ := meet U W Y (by omega)
  have le : H x ≤ a * (v*N x) :=
    (hh x).trans (mul_le_mul_of_nonneg_left (lu x hx) ha)
  have h₃ := lw x h₁
  have h₄ := ly x h₂
  simp only [scaled, Pi.add_apply] at h₃ h₄
  apply le_of_mul_le_mul_right _ (hd x hn)
  linarith only [le, h₃, h₄]

/-- Exact scalar shift and normalization on each homogeneous sector. See `lem:complete`. -/
theorem homogeneous {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (K N : V → ℝ) (s d v : ℝ) (i : ℕ) (hd : 0 < d) (hi : Level K N i v) :
    Level (fun x => K x + s * N x) (fun x => d * N x) i ((v+s)/d) := by
  have h (x : V) : (v+s)/d * (d*N x) = v*N x + s*N x := by
    rw [← mul_assoc, div_mul_cancel₀ _ hd.ne', add_mul]
  constructor
  · obtain ⟨U, hu, lu⟩ := hi.low
    refine ⟨U, hu, fun x hx => ?_⟩
    rw [h]
    exact add_le_add (lu x hx) le_rfl
  obtain ⟨U, hu, lu⟩ := hi.high
  refine ⟨U, hu, fun x hx => ?_⟩
  rw [h]
  exact add_le_add (lu x hx) le_rfl

end LabelShift
