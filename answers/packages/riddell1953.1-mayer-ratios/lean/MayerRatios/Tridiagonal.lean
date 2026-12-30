module

public import MayerRatios.TridiagonalMoments
public import MayerRatios.TridiagonalBand
public import MayerRatios.MatrixFailure

@[expose] public section

namespace MayerRatios

open scoped Classical

namespace Threshold

open Polynomial Spectral

/-- Gram–Schmidt on monomials with bounded multiplication by the coordinate. -/
theorem jacobiFromSquares {M : ℕ → ℝ} {B : ℝ} (h₀ : M 0 = 1)
    (hp : ∀ k (c : Fin k → ℝ), c ≠ 0 → 0 < hankel M k c)
    (hb : ∀ k (c : Fin k → ℝ), hankel (fun n => M (n+2)) k c ≤ B^2 * hankel M k c) :
    ∃ J, JacobiModel M B J := by
  let core := momentCore hp
  let T : ℝ[X] →ₗ[ℝ] ℝ[X] := LinearMap.mul ℝ ℝ[X] X
  have mulX (p : ℝ[X]) : T p = X*p := LinearMap.mul_apply' _ _
  let v := fun i : ℕ => (X:ℝ[X])^i
  have hv : LinearIndependent ℝ v := by
    simpa only [coe_basisMonomials,monomial_one_right_eq_X_pow] using
      (basisMonomials ℝ).linearIndependent
  have he : (fun n => core.inner (v 0) (v n)) = M := by
    funext n
    simp only [core,v,core_inner,pow_zero,one_mul,monomial_value]
  have hT (p q : ℝ[X]) : core.inner (T p) q = core.inner p (T q) := by
    simp only [core,core_inner,mulX,mul_comm X p,mul_assoc]
  have hs (i : ℕ) : T (v i) = v (i+1) := (mulX _).trans (pow_succ' X i).symm
  have hB (p : ℝ[X]) : core.inner (T p) (T p) ≤ B^2 * core.inner p p := by
    simp only [core,core_inner,mulX]
    exact shift_bound hb p
  have hu : core.inner (v 0) (v 0) = 1 := (congrFun he 0).trans h₀
  have hj := core_model core T v hT hB hs hu hv
  rw [he] at hj
  exact hj

end Threshold

/-- Even without imposing a bound on the entries, the gap example fails. -/
theorem gapNoJacobi (J : ℕ → ℕ → ℝ)
    (hs : ∀ i j, J i j = J j i) (hb : ∀ i j, i+1 < j → J i j = 0) :
    ¬ ∀ n, firstColumn J n 0 = moment (shell 4) n := by
  intro h
  obtain ⟨c,hc⟩ := negativeSquare.2
  exact hc.not_ge (Threshold.Band.nonneg hs hb h _ c)

end MayerRatios
