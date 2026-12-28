module

public import StoppingBasis.Prime

@[expose] public section
open Finset Function Matrix
open scoped Classical
noncomputable section

namespace StoppingBasis


/-- Nonvanishing of the weighted Vandermonde determinant. See `lem:weighted`. -/
theorem weightedDet {K : Type} [Field K] {R : ℕ}
    (u v : Fin R → K) (hu : ∀ j, u j ≠ 0) (hv : Injective v)
    (A : Matrix (Fin R) (Fin R) K) (hA : ∀ i j, A i j = v j ^ i.val * u j) :
    A.det ≠ 0 := by
  have h : A = (vandermonde v)ᵀ * Matrix.diagonal u := by
    ext i j
    rw [Matrix.mul_diagonal, transpose_apply, vandermonde_apply]
    exact hA i j
  rw [h, det_mul, det_transpose, det_diagonal]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hv) (prod_ne_zero_iff.mpr (fun j _ => hu j))

/-- Recovery over the coefficient field from a normalized observation matrix. See `thm:descent`. -/
theorem descent {K L S A : Type} [Field K] [Field L] [Field S] [CommRing A]
    {R : ℕ} (ι : K →+* L) (η : A →+* L) (σ : A →+* S) (he : Injective η)
    (C : Matrix (Fin R) (Fin R) K) (H : Matrix (Fin R) (Fin R) L)
    (W : Matrix (Fin R) (Fin R) A) (u v : Fin R → S)
    (hu : ∀ j, u j ≠ 0) (hv : Injective v)
    (hw : ∀ i j, σ (W i j) = v j ^ i.val * u j)
    (hc : C.map ι * H = W.map η)
    (b : Fin R → K) (g : Fin R → L) (hg : C.map ι *ᵥ g = ι ∘ b) :
    ∃! f : Fin R → K, C *ᵥ f = b ∧ g = ι ∘ f := by
  have hs : (W.map σ).det ≠ 0 := weightedDet u v hu hv _ hw
  have hw0 : W.det ≠ 0 := by
    intro h
    apply hs
    change (σ.mapMatrix W).det = 0
    rw [← σ.map_det, h, map_zero]
  have hl : (W.map η).det ≠ 0 := by
    change (η.mapMatrix W).det ≠ 0
    rw [← η.map_det]
    exact fun h => hw0 (he (h.trans (map_zero η).symm))
  rw [← hc, det_mul] at hl
  have hcL : (C.map ι).det ≠ 0 := left_ne_zero_of_mul hl
  have hcK : C.det ≠ 0 := by
    intro h
    apply hcL
    change (ι.mapMatrix C).det = 0
    rw [← ι.map_det, h, map_zero]
  let f := C⁻¹ *ᵥ b
  have hf : C *ᵥ f = b := by
    unfold f
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hcK), one_mulVec]
  have heq : g = ι ∘ f := by
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hcL))
    rw [hg, ← hf]
    ext i
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine ⟨f, ⟨hf, heq⟩, ?_⟩
  intro y hy
  exact Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hcK)) (hy.1.trans hf.symm)

/-- The leading coefficient at a pole for a derivation with a unit or simple zero. See `lem:pole`. -/
theorem pole {K : Type} [Field K] [CharZero K] (n d : ℕ) (hn : 0 < n) (hd : d ≤ 1)
    (u a : K) (hu : u ≠ 0) (ha : a ≠ 0) :
    (n:K) * ((n:K)+1-d) * u^2 * a ≠ 0 := by
  have h : (n:K) + 1 - d ≠ 0 := by
    rw [← Nat.cast_add_one, ← Nat.cast_sub (show d ≤ n+1 by omega)]
    exact Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') h)
    (pow_ne_zero _ hu)) ha

end StoppingBasis
