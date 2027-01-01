module

public import ReceiverTest.GoodExponential

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

namespace Concentration

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C d : ℝ} {μ : Measure (Row n)}

lemma space_le_full (x : Fin n → ℝ) (b : ℝ) (fit : Bool) :
    space x b fit ≤ fullSpace x b := by
  cases fit
  · exact sender_le_full _ _
  · exact le_rfl

lemma projection_mem (x : Fin n → ℝ) (b : ℝ) (fit : Bool) (v : E n) :
    (space x b fit).starProjection v ∈ fullSpace x b :=
  space_le_full x b fit ((space x b fit).starProjection_apply_mem v)

namespace Setting

variable (H : Setting x b c C d μ)
include H

lemma atom_center {v : E n} (hv : v ∈ fullSpace x b) (e : Pair n) :
    ∑ s, weight x b e s * ⟪atom x b e s,v⟫ = 0 := by
  obtain ⟨w,rfl⟩ := hv
  simp only [atom_inner_design H.params]
  exact (value_moments H.params w e).1

lemma atom_inner (u v : E n) :
    ∑ z : Pair n × State, weight x b z.1 z.2 * ⟪atom x b z.1 z.2,u⟫ *
      ⟪atom x b z.1 z.2,v⟫ = ⟪u,v⟫ := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun z _ => ?_
  rw [atom, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left, conj_trivial]
  have hp := H.params.weight_pos z.1 z.2
  have hs := Real.sqrt_pos.mpr hp
  change weight x b z.1 z.2 * (1 / Real.sqrt (weight x b z.1 z.2) * u z) *
    (1 / Real.sqrt (weight x b z.1 z.2) * v z) = v z * u z
  field_simp
  rw [Real.sq_sqrt hp.le]

lemma atom_variance (v : E n) :
    ∑ e, ∑ s, weight x b e s * ⟪atom x b e s,v⟫^2 = ‖v‖^2 := by
  have he := H.atom_inner v v
  rw [Fintype.sum_prod_type, real_inner_self_eq_norm_sq] at he
  simpa only [mul_assoc, sq] using he

lemma atom_bound {v : E n} (hv : v ∈ fullSpace x b) (e : Pair n) (s : State) :
    d * ⟪atom x b e s,v⟫^2 ≤ leverage c C * ‖v‖^2 := by
  obtain ⟨w,rfl⟩ := hv
  have he := value_le H.params H.size w e s
  rw [H.nq] at he
  rw [atom_inner_design H.params]
  exact he

lemma small_atom {v : E n} (hv : v ∈ fullSpace x b) {σ : ℝ} (hs : 0 < σ)
    (ha : ‖v‖^2 ≤ scale c C * σ^2) (e : Pair n) (s : State) :
    |⟪atom x b e s,v⟫| ≤ σ := by
  have hL := H.Lpos
  have hS := zero_lt_one.trans_le H.scale_one
  have hh : leverage c C * scale c C ≤ d := by
    apply le_trans _ H.density
    rw [sq]
    exact mul_le_mul_of_nonneg_right H.scale_L hS.le
  have h := (H.atom_bound hv e s).trans (mul_le_mul_of_nonneg_left ha hL.le)
  rw [← mul_assoc] at h
  have he := le_of_mul_le_mul_left (h.trans
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _))) H.dpos
  simpa only [abs_of_pos hs] using sq_le_sq.mp he

variable [IsProbabilityMeasure μ]

lemma direction {v : E n} (hv : v ∈ fullSpace x b) {σ : ℝ} (hs : 0 < σ)
    (ha : ‖v‖^2 ≤ scale c C * σ^2) :
    Likely μ (cost n) (fun ω => |⟪eta x b ω.1,v⟫| ≤ σ * Real.log n ^ 2) := by
  simp only [eta, sum_inner]
  exact H.bounded_sum (fun e s => ⟪atom x b e s,v⟫) σ hs
    (H.atom_center hv) (H.small_atom hv hs ha) ((H.atom_variance v).trans_le ha)

lemma projection (fit : Bool) (v : E n) {σ : ℝ} (hs : 0 < σ)
    (ha : ‖v‖^2 ≤ scale c C * σ^2) :
    Likely μ (cost n)
      (fun ω => |⟪v,quadraticFit x b fit ω.1⟫| ≤ σ * Real.log n ^ 2) := by
  have hb := pow_le_pow_left₀ (norm_nonneg _)
    ((space x b fit).norm_starProjection_apply_le v) 2
  apply (H.direction (projection_mem x b fit v) hs (hb.trans ha)).mono
  intro ω hω
  rw [quadraticFit, ← Submodule.inner_starProjection_left_eq_right, real_inner_comm]
  exact hω

end Setting

end Concentration
end Dense
end ReceiverTest
