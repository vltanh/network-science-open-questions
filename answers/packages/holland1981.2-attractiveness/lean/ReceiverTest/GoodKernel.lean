module

public import ReceiverTest.GoodDirection
public import ReceiverTest.Cubic

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

namespace Concentration

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C d : ℝ} {μ : Measure (Row n)}

abbrev Position (n : ℕ) := Pair n × State

def probe (x : Fin n → ℝ) (b : ℝ) (fit : Bool) (i : Position n) :=
  (space x b fit).starProjection (atom x b i.1 i.2)

def kernel (x : Fin n → ℝ) (b : ℝ) (fit : Bool) (i j : Position n) :=
  ⟪probe x b fit i,probe x b fit j⟫

def cubicFit (x : Fin n → ℝ) (b : ℝ) (fit : Bool) (A : Digraph n) :=
  ∑ i : Position n, weight x b i.1 i.2 * (∑ e, kernel x b fit i (e,draw A e))^3

lemma kernel_symm (x : Fin n → ℝ) (b : ℝ) (fit : Bool) (i j : Position n) :
    kernel x b fit i j = kernel x b fit j i := real_inner_comm _ _

lemma kernel_atom (x : Fin n → ℝ) (b : ℝ) (fit : Bool) (i j : Position n) :
    kernel x b fit i j = ⟪atom x b j.1 j.2,probe x b fit i⟫ := by
  rw [kernel_symm]
  exact projection_inner _ _ _ ((space x b fit).starProjection_apply_mem _)

lemma kernel_field (x : Fin n → ℝ) (b : ℝ) (fit : Bool) (A : Digraph n) (i : Position n) :
    (∑ e, kernel x b fit i (e,draw A e)) = ⟪atom x b i.1 i.2,quadraticFit x b fit A⟫ := by
  rw [quadraticFit, eta, map_sum, inner_sum]
  exact sum_congr rfl fun e _ => (kernel_symm _ _ _ _ _).trans (kernel_atom _ _ _ _ _)

lemma kernel_diagonal (x : Fin n → ℝ) (b : ℝ) (fit : Bool)
    (B : OrthonormalBasis (Fin (Module.finrank ℝ (space x b fit))) ℝ (space x b fit))
    (i : Position n) :
    kernel x b fit i i = ∑ j, ⟪atom x b i.1 i.2,(B j : E n)⟫^2 := by
  let S := space x b fit
  let v := S.orthogonalProjectionOnto (atom x b i.1 i.2)
  change ⟪v,v⟫ = _
  rw [real_inner_self_eq_norm_sq, ← B.sum_sq_norm_inner_left v]
  simp only [v, S, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Real.norm_eq_abs, sq_abs]

lemma space_rank (x : Fin n → ℝ) (b : ℝ) (fit : Bool) :
    (Module.finrank ℝ (space x b fit) : ℝ) ≤ 2*n := by
  have he := Submodule.finrank_mono (space_le_full x b fit)
  have hd := (design x b).finrank_range_le
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hd
  have h : Module.finrank ℝ (space x b fit) ≤ 2*n := by
    rw [two_mul]
    exact he.trans hd
  exact_mod_cast h

namespace Setting

variable (H : Setting x b c C d μ)
include H

lemma kernel_center (fit : Bool) (i : Position n) (e : Pair n) :
    ∑ s, weight x b e s * kernel x b fit i (e,s) = 0 := by
  simp only [kernel_atom]
  exact H.atom_center (projection_mem x b fit _) e

lemma kernel_reproduce (fit : Bool) (i k : Position n) :
    ∑ j : Position n, weight x b j.1 j.2 * kernel x b fit i j * kernel x b fit k j =
      kernel x b fit i k := by
  refine (sum_congr rfl fun j _ => ?_).trans (H.atom_inner (probe x b fit i) (probe x b fit k))
  rw [kernel_atom, kernel_atom]

lemma probe_norm (fit : Bool) (i : Position n) : ‖probe x b fit i‖^2 ≤ leverage c C / d := by
  have hm : probe x b fit i ∈ space x b fit := (space x b fit).starProjection_apply_mem _
  have he := H.atom_bound (space_le_full x b fit hm) i.1 i.2
  have hh : ⟪atom x b i.1 i.2,probe x b fit i⟫ = ‖probe x b fit i‖^2 := by
    rw [← kernel_atom, kernel, real_inner_self_eq_norm_sq]
  rw [hh] at he
  rcases eq_or_ne (probe x b fit i) 0 with hz|hz
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg H.Lpos.le H.dpos.le
  rw [le_div_iff₀ H.dpos]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
  linarith only [he]

lemma kernel_bound (fit : Bool) (i j : Position n) :
    |kernel x b fit i j| ≤ leverage c C / d := by
  apply (abs_real_inner_le_norm _ _).trans
  nlinarith only [H.probe_norm fit i, H.probe_norm fit j,
    sq_nonneg (‖probe x b fit i‖ - ‖probe x b fit j‖)]

lemma kernel_trace (fit : Bool) :
    (∑ i : Position n, weight x b i.1 i.2 * kernel x b fit i i) =
      (Module.finrank ℝ (space x b fit) : ℝ) := by
  let B := stdOrthonormalBasis ℝ (space x b fit)
  simp only [kernel_diagonal x b fit B, mul_sum]
  rw [sum_comm]
  have h (j) : ∑ i : Position n, weight x b i.1 i.2 * ⟪atom x b i.1 i.2,(B j : E n)⟫^2 = 1 := by
    rw [Fintype.sum_prod_type, H.atom_variance, Submodule.norm_coe, B.norm_eq_one, one_pow]
  simp [h]

lemma cubicFit_eq (fit : Bool) (A : Digraph n) (w : Effects n)
    (hw : design x b w = quadraticFit x b fit A) :
    cubicFit x b fit A = cubic x b w := by
  simp only [cubicFit, kernel_field, ← hw, atom_inner_design H.params]
  rw [Fintype.sum_prod_type]
  rfl

lemma cubic_moment [IsProbabilityMeasure μ] (fit : Bool) :
    (∫ ω, (cubicFit x b fit ω.1)^2 ∂μ) ≤
      300 * (leverage c C / d * (2*n)) + (leverage c C / d * (2*n))^2 := by
  have ha := div_pos H.Lpos H.dpos
  have ha₁ := (div_le_one H.dpos).mpr (H.scale_L.trans H.dscale)
  have hh := Cubic.cubicMoment μ observed (weight x b) (kernel x b fit) (leverage c C / d)
    measurable_observed H.indep H.law (fun e s => (H.params.weight_pos e s).le) H.params.weight_sum
    (kernel_symm x b fit) (H.kernel_center fit) (H.kernel_reproduce fit)
    ha ha₁ (H.kernel_bound fit)
  dsimp only at hh
  rw [H.kernel_trace fit] at hh
  apply hh.trans
  have he := mul_le_mul_of_nonneg_left (space_rank x b fit) ha.le
  exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    (pow_le_pow_left₀ (by positivity) he _)

end Setting

end Concentration
end Dense
end ReceiverTest
