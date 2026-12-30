module

public import MayerRatios.RodRate
public import MayerRatios.Cayley

@[expose] public section

namespace MayerRatios.ShiftRoot

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n : ℕ} {f : Space d → ℝ}

def signKernel (f : Space d → ℝ) (x : Fin n → Space d) :=
  (-1:ℝ)^n * connectedKernel (Fin n) f x

lemma sign_int (hf : Repulsive f) : Integrable (signKernel (n := n) f) volume :=
  (connectedIntegrable _ hf).2.const_mul _

def norm (f : Space d → ℝ) (n : ℕ) : ℝ := (mass f)^n * n.factorial

lemma norm_pos (hf : Repulsive f) : 0 < norm f n := by
  have : 0 < mass f := hf.pos
  unfold norm
  positivity

lemma sign_mass (hf : Repulsive f) :
    (∫ x : Fin n → Space d, signKernel f x) = norm f n * rooted f n := by
  unfold signKernel
  rw [integral_const_mul,connectedIntegral _ hf,tsum_fintype,Tree.sum_integral hf,
    Fintype.card_fin,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,norm,mul_assoc]

lemma other_mass (hf : Repulsive f) (i : Fin d) :
    (∫ x : Fin n → Space d, ∑ p, score i f (reroot p d x)) = norm f n * rod n := by
  rw [total_mass _ hf i,cayley,Fintype.card_fin,norm,rod,div_pow]
  field_simp

lemma total_bound (hf : Repulsive f) (i : Fin d)
    (h : ∀ x : Fin n → Space d, Function.Injective (fun v => pinned x v i) →
      (∀ j, 0 < x j i) → score i f x ≤ signKernel f x) : rod n ≤ rooted f n := by
  apply le_of_mul_le_mul_left _ (norm_pos (n := n) hf)
  rw [← sign_mass hf,← other_mass hf i]
  apply integral_mono_ae (total_int _ hf i) (sign_int hf)
  filter_upwards [coordinate_distinct (Fin n) i] with x hx
  obtain ⟨y,hy,h₀,hs,hk⟩ := least_sum (f := f) i x hx
  rw [hs,signKernel,← hk f hf]
  exact h y hy h₀

lemma total_eq (hf : Repulsive f) (i : Fin d)
    (h : ∀ x : Fin n → Space d, Function.Injective (fun v => pinned x v i) →
      (∀ j, 0 < x j i) → score i f x = signKernel f x) : rooted f n = rod n := by
  apply mul_left_cancel₀ (norm_pos hf (n := n)).ne'
  rw [← sign_mass hf,← other_mass hf i]
  apply integral_congr_ae
  filter_upwards [coordinate_distinct (Fin n) i] with x hx
  obtain ⟨y,hy,h₀,hs,hk⟩ := least_sum (f := f) i x hx
  rw [hs,signKernel,← hk f hf]
  exact (h y hy h₀).symm

end
end MayerRatios.ShiftRoot
