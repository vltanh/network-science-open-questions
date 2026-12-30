module

public import MayerRatios.ConcaveSplitSupport
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

namespace MayerRatios.Concave.Split

open Finset
open scoped Classical
noncomputable section

/-- A continuous piecewise affine multiplier with a possible corner at k+1. -/
def shape (k : ℕ) (p : Fin 3 → ℝ) (i : ℕ) : ℝ :=
  p 0 + p 1 * (i:ℝ) + p 2 * ((i-(k+1):ℕ):ℝ)

def direction (w : ℕ → ℝ) (k : ℕ) (p : Fin 3 → ℝ) (i : ℕ) : ℝ :=
  w i * shape k p i

lemma direction_add (w : ℕ → ℝ) (k : ℕ) (p q : Fin 3 → ℝ) (i : ℕ) :
    direction w k (p+q) i = direction w k p i + direction w k q i := by
  simp only [direction,shape,Pi.add_apply]
  ring

lemma direction_smul (w : ℕ → ℝ) (k : ℕ) (a : ℝ) (p : Fin 3 → ℝ) (i : ℕ) :
    direction w k (a • p) i = a * direction w k p i := by
  simp only [direction,shape,Pi.smul_apply,smul_eq_mul]
  ring

def probe (n : ℕ) (w : ℕ → ℝ) (k : ℕ) (y : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℂ where
  toFun p := wave n (direction w k p) y
  map_add' p q := by
    simp only [wave,direction_add,Complex.ofReal_add,add_mul,sum_add_distrib]
  map_smul' a p := by
    change wave n (direction w k (a • p)) y = a • wave n (direction w k p) y
    simp only [wave,direction_smul,Complex.real_smul,Complex.ofReal_mul,mul_assoc,mul_sum]

lemma kernel (n : ℕ) (w : ℕ → ℝ) (k : ℕ) (y : ℝ) :
    ∃ p : Fin 3 → ℝ, p ≠ 0 ∧ wave n (direction w k p) y = 0 := by
  let L := probe n w k y
  have h : ¬Function.Injective L := by
    intro hi
    have hr := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_fin_fun,Complex.finrank_real_complex] at hr
    omega
  unfold Function.Injective at h
  push Not at h
  obtain ⟨p,q,he,hne⟩ := h
  refine ⟨p-q,sub_ne_zero.mpr hne,?_⟩
  change L (p-q) = 0
  rw [map_sub,he,sub_self]

lemma nonzero {n k : ℕ} {w : ℕ → ℝ} (hw : Weights n w) (hk : Turn w k)
    {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    ∃ i < n, direction w k p i ≠ 0 := by
  by_contra h
  push Not at h
  have he (i : ℕ) (hi : 0 < w i) : shape k p i = 0 :=
    (mul_eq_zero.mp (h i (before hw hi))).resolve_left hi.ne'
  have hl := he k hk.left
  have hm := he (k+1) hk.mid
  have hr := he (k+2) hk.right
  simp only [shape,Nat.sub_eq_zero_of_le k.le_succ,Nat.sub_self,
    show k+2-(k+1) = 1 by omega,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_zero,mul_zero,mul_one,add_zero] at hl hm hr
  have hb : p 1 = 0 := by linarith only [hl,hm]
  simp only [hb,zero_mul,add_zero] at hl hr
  apply hp
  funext j
  fin_cases j
  · exact hl
  · exact hb
  · change p 2 = 0
    linarith only [hl,hr]

end
end MayerRatios.Concave.Split
