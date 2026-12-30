module

public import MayerRatios.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

namespace MayerRatios.Threshold.Spectral

open Finset InnerProductSpace Submodule
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v Q : ℕ → E} {T : E →ₗ[ℝ] E}

/-- Resolution of the inner product along a finite orthonormal segment. -/
lemma expand (hQ : Orthonormal ℝ Q) {n : ℕ} {x : E}
    (hx : x ∈ span ℝ (Q '' Set.Iio n)) (y : E) :
    inner ℝ x y = ∑ j ∈ range n, inner ℝ x (Q j) * inner ℝ (Q j) y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    have hi' : i < n := hi
    simp [orthonormal_iff_ite.mp hQ,hi']
  | zero => simp
  | add x x' _ _ ih ih' => simp only [inner_add_left,add_mul,sum_add_distrib,← ih,← ih']
  | smul t x _ ih =>
    simp only [real_inner_smul_left,mul_assoc,← mul_sum,← ih]

lemma initial (h₀ : inner ℝ (v 0) (v 0) = 1) :
    gramSchmidtNormed ℝ v 0 = v 0 := by
  have hn : ‖v 0‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h₀
    nlinarith only [h₀,norm_nonneg (v 0)]
  have he : gramSchmidt ℝ v 0 = v 0 := gramSchmidt_bot ℝ v
  simp [gramSchmidtNormed,he,hn]

/-- If T shifts the original sequence, it raises the orthogonal filtration by one. -/
lemma step_span (hs : ∀ i, T (v i) = v (i+1)) (i : ℕ) :
    T (gramSchmidtNormed ℝ v i) ∈ span ℝ (gramSchmidtNormed ℝ v '' Set.Iio (i+2)) := by
  have hv : gramSchmidtNormed ℝ v i ∈ span ℝ (v '' Set.Iio (i+1)) := by
    rw [← span_gramSchmidt_Iio ℝ,← span_gramSchmidtNormed]
    exact subset_span (Set.mem_image_of_mem _ (Nat.lt_succ_self i))
  rw [span_gramSchmidtNormed,span_gramSchmidt_Iio,← mem_comap]
  refine (span_le.mpr ?_ : span ℝ (v '' Set.Iio (i+1)) ≤
    (span ℝ (v '' Set.Iio (i+2))).comap T) hv
  rintro _ ⟨j,hj,rfl⟩
  change T (v j) ∈ span ℝ (v '' Set.Iio (i+2))
  rw [hs]
  exact subset_span (Set.mem_image_of_mem _ (Nat.succ_lt_succ hj))

def entry (T : E →ₗ[ℝ] E) (Q : ℕ → E) (i j : ℕ) := inner ℝ (T (Q i)) (Q j)

lemma symmetry (hT : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y)) (Q : ℕ → E) (i j : ℕ) :
    entry T Q i j = entry T Q j i := by
  rw [entry,entry,hT,real_inner_comm]

lemma band (hQ : Orthonormal ℝ Q) (hstep : ∀ i, T (Q i) ∈ span ℝ (Q '' Set.Iio (i+2)))
    (i j : ℕ) (h : i+1 < j) : entry T Q i j = 0 := by
  rw [entry,expand hQ (hstep i)]
  refine sum_eq_zero fun k hk => ?_
  have hkj : k ≠ j := (lt_of_lt_of_le (mem_range.mp hk) (show i+2 ≤ j by omega)).ne
  rw [hQ.2 hkj,mul_zero]

lemma column (hT : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hs : ∀ i, T (v i) = v (i+1)) (hQ : Orthonormal ℝ Q) (h₀ : Q 0 = v 0)
    (hstep : ∀ i, T (Q i) ∈ span ℝ (Q '' Set.Iio (i+2))) (n i : ℕ) :
    firstColumn (entry T Q) n i = inner ℝ (Q i) (v n) := by
  induction n generalizing i with
  | zero => rw [firstColumn,← h₀,orthonormal_iff_ite.mp hQ]
  | succ n ih =>
    rw [firstColumn,← hs,← hT,expand hQ (hstep i)]
    simp only [entry,ih]

end
end MayerRatios.Threshold.Spectral
