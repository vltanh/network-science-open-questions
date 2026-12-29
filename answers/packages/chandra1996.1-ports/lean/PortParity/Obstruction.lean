module

public import PortParity.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PortParity



/-- The complementary ports at a given vertex have different destinations. See `lem:ports`. -/
theorem portPair (s x : Bit) : s + x ≠ s + (x + 1) := by
  simp

/-- The initial bit handles the first hit and subtraction handles all others. See `lem:consecutive`. -/
theorem consecutive {E : Type} (A : ℕ → (E → Bit) → Bit)
    (δ : ℕ → Bit) (t : ℕ) (L : (E → Bit) →ₗ[Bit] (Fin t → Bit))
    (b : Fin t → Bit)
    (hL : ∀ x (i : Fin t), L x i = A (i.val+1) x - A i.val x)
    (hb : ∀ i : Fin t, b i = δ i.val - δ (i.val+1)) :
    evades A δ t ↔ ∃ x, L x = b := by
  constructor
  · rintro ⟨x, s, h⟩
    use x
    funext i
    rw [hL, hb]
    have he := (h (i.val+1) i.isLt).trans (h i.val i.isLt.le).symm
    unfold atHit at he
    linear_combination (norm := ring) he
  · rintro ⟨x, hx⟩
    refine ⟨x, 1-A 0 x-δ 0, ?_⟩
    intro i hi
    induction i with
    | zero => unfold atHit; ring
    | succ i ih =>
      have he := congrFun hx ⟨i, hi⟩
      rw [hL, hb] at he
      specialize ih (by omega)
      unfold atHit at *
      change A (i+1) x - A i x = δ i - δ (i+1) at he
      linear_combination (norm := ring) he + ih

/-- Failure to evade has an affine dependency certificate. See `thm:witness`. -/
theorem witness {E : Type} (A : ℕ → (E → Bit) → Bit)
    (δ : ℕ → Bit) (t : ℕ) (L : (E → Bit) →ₗ[Bit] (Fin t → Bit))
    (b : Fin t → Bit)
    (hL : ∀ x (i : Fin t), L x i = A (i.val+1) x - A i.val x)
    (hb : ∀ i : Fin t, b i = δ i.val - δ (i.val+1)) :
    ¬ evades A δ t ↔ ∃ f : (Fin t → Bit) →ₗ[Bit] Bit, f.comp L = 0 ∧ f b = 1 := by
  rw [consecutive A δ t L b hL hb]
  constructor
  · intro h
    have ne : (LinearMap.range L).mkQ b ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact h
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one Bit ne
    refine ⟨f.comp (LinearMap.range L).mkQ, ?_, hf⟩
    ext x
    have he : (LinearMap.range L).mkQ (L x) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl⟩
    simp [he]
  · rintro ⟨f, h, hb'⟩ ⟨x, rfl⟩
    have hz : f (L x) = 0 := DFunLike.congr_fun h x
    exact zero_ne_one (hz.symm.trans hb')

end PortParity
