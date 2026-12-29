module

public import RandomMetric.Distances

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RandomMetric

variable {V : Type}

variable {C J : Type} [Fintype J]

private theorem peakAdd (c : V → C) (s : V → J → ℝ) (u : V) (a b : C → Option J → ℝ) :
    peak c s u (a + b) = peak c s u a + peak c s u b := by
  simp only [peak, Pi.add_apply, mul_add, sum_add_distrib]
  ring

private theorem peakMul (c : V → C) (s : V → J → ℝ) (u : V) (a : C → Option J → ℝ)
    (r : ℝ) : peak c s u (r • a) = r * peak c s u a := by
  have he : (∑ j, s u j * (r * a (c u) (some j))) = r * ∑ j, s u j * a (c u) (some j) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [peak, Pi.smul_apply, smul_eq_mul, he]
  ring

private def transform (G : V → V → Prop) (c : V → C) (s : V → J → ℝ) :
    (C → Option J → ℝ) →ₗ[ℝ] (((C × J) ⊕ (V × V)) → ℝ) where
  toFun := test G c s
  map_add' := by
    intro a b
    funext i
    rcases i with ⟨k, j⟩ | ⟨u, v⟩
    · rfl
    simp only [test, Pi.add_apply, peakAdd]
    split <;> ring
  map_smul' := by
    intro r a
    funext i
    rcases i with ⟨k, j⟩ | ⟨u, v⟩
    · rfl
    simp only [test, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, peakMul]
    split <;> ring

/-- A normed host of dimension bounded by the code size. See `thm:realization`. -/
theorem realization {V C J : Type} [Fintype V] [Fintype C] [Fintype J] [Nonempty J]
    (G : V → V → Prop) (c : V → C) (s : V → J → ℝ) (h : Code G c s) :
    ∃ U : Submodule ℝ (((C × J) ⊕ (V × V)) → ℝ),
      Module.finrank ℝ U ≤ Fintype.card C * (Fintype.card J + 1) ∧
      ∃ f : V → U, ∀ x y, ‖f x - f y‖ = gap G x y := by
  let R := transform G c s
  refine ⟨R.range, ?_, fun x => R.rangeRestrict (feature c s x), ?_⟩
  · apply R.finrank_range_le.trans
    simp [Module.finrank_pi_fintype]
  · intro x y
    exact distances G c s h x y

end RandomMetric
