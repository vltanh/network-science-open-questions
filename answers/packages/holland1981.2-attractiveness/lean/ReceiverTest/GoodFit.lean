module

public import ReceiverTest.GoodMutual
public import ReceiverTest.GoodKernel

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

namespace Concentration

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C d : ℝ} {μ : Measure (Row n)}

def cubicCost (c C : ℝ) (n : ℕ) :=
  (600 * leverage c C + 4 * leverage c C ^ 2) / Real.log n ^ 3

private lemma cubic_ratio {N d L u : ℝ} (hn : 0 < N) (hd : 1 ≤ d) (hl : 0 < L)
    (hu : 0 < u) (hd' : u^10 ≤ d) (hh : N^2 < d^3) :
    (300 * (L / d * (2*N)) + (L / d * (2*N))^2) / (Real.sqrt N / u)^2 ≤
      (600 * L + 4 * L^2) / u^3 := by
  have hdp := zero_lt_one.trans_le hd
  have hs := Real.sqrt_pos.mpr hdp
  have h₁ : 1/d ≤ 1/Real.sqrt d :=
    div_le_div_of_nonneg_left zero_le_one hs (Real.sqrt_le_self_iff.mpr (.inr hd))
  have h₂ : N/d^2 ≤ 1/Real.sqrt d := by
    rw [div_le_div_iff₀ (by positivity) hs, one_mul]
    have h : N ≤ d * Real.sqrt d := by
      rw [← sq_le_sq₀ hn.le (by positivity), mul_pow, Real.sq_sqrt hdp.le]
      exact hh.le.trans_eq (by ring)
    apply (mul_le_mul_of_nonneg_right h hs.le).trans_eq
    rw [mul_assoc, Real.mul_self_sqrt hdp.le, sq]
  have h₃ : u^5 ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hd')
  calc
    _ = (600*L*(1/d) + 4*L^2*(N/d^2))*u^2 := by
      rw [div_pow (Real.sqrt N), Real.sq_sqrt hn.le]
      field_simp
      ring
    _ ≤ (600*L*(1/Real.sqrt d) + 4*L^2*(1/Real.sqrt d))*u^2 :=
      mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))) (sq_nonneg _)
    _ = ((600*L+4*L^2)*u^2)/Real.sqrt d := by ring
    _ ≤ ((600*L+4*L^2)*u^2)/u^5 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h₃
    _ = _ := by field_simp

namespace Setting

variable (H : Setting x b c C d μ) [IsProbabilityMeasure μ]
include H

lemma cubic_event (fit : Bool) :
    Likely μ (cubicCost c C n) (fun ω =>
      (n:ℝ)^2 < d^3 → |cubicFit x b fit ω.1| ≤ Real.sqrt n / Real.log n) := by
  by_cases hh : (n:ℝ)^2 < d^3
  · have hi : Integrable (fun ω => (cubicFit x b fit ω.1)^2) μ :=
      (Integrable.of_finite (f := fun A => (cubicFit x b fit A)^2)).comp_measurable measurable_fst
    have ht := div_pos (Real.sqrt_pos.mpr H.npos) H.log_pos
    have ht' := markov_square μ (fun ω => cubicFit x b fit ω.1) _ ht hi
    have hr := cubic_ratio H.npos H.one_le_d H.Lpos H.log_pos H.cutoff hh
    apply le_trans _ (ht'.trans ((div_le_div_of_nonneg_right (H.cubic_moment fit)
      (sq_nonneg _)).trans hr))
    exact measureReal_mono fun ω hω => lt_of_not_ge (fun he => hω fun _ => he)
  · have hl := H.Lpos
    have ht := H.log_pos
    unfold Likely
    simp only [hh, false_implies, not_true_eq_false, Set.ofPred_false, measureReal_empty]
    unfold cubicCost
    positivity

lemma coordinate_event (fit : Bool) (i j : Fin n) :
    Likely μ (cost n) (fun ω =>
      |⟪coord x b i j,quadraticFit x b fit ω.1⟫| ≤ radius n d) := by
  have he := coord_le H.params H.size i j
  rw [H.nq] at he
  have hs := one_div_pos.mpr (Real.sqrt_pos.mpr H.dpos)
  have hu : 4*K c C ≤ scale c C := by
    apply le_trans _ H.scale_L
    unfold leverage
    linarith only [H.params.K_pos]
  have ha : ‖coord x b i j‖^2 ≤ scale c C * (1 / Real.sqrt d)^2 := by
    rw [div_pow, one_pow, Real.sq_sqrt H.dpos.le, ← mul_div_assoc, mul_one, le_div_iff₀ H.dpos,
      mul_comm]
    exact he.trans hu
  exact (H.projection fit (coord x b i j) hs ha).mono fun _ h =>
    h.trans_eq (by unfold radius; ring)

lemma fit_event (fit : Bool) :
    Likely μ ((n:ℝ)*(n*cost n) + cost n + cubicCost c C n) (fun ω =>
      (n:ℝ)^2 < d^3 → ∃ w : Effects n, admissible fit w ∧
        design x b w = quadraticFit x b fit ω.1 ∧ small w (radius n d) ∧
        |linearMut x b w| ≤ d^2 * (radius n d)^2 ∧
        |cubic x b w| ≤ Real.sqrt n / Real.log n) := by
  have hs := Likely.all (fun i => Likely.all (H.coordinate_event fit i))
  rw [Fintype.card_fin] at hs
  refine ((hs.add (H.linear_event fit)).add (H.cubic_event fit)).mono ?_
  intro ω h hh
  obtain ⟨w,hw,he⟩ := (mem_space_iff fit _).mp
    (quadraticFit_mem (x := x) (b := b) fit ω.1)
  refine ⟨w,hw,he,?_,?_,?_⟩
  · intro i j
    rw [sh, ← coord_inner_design H.params H.size w, he]
    exact h.1.1 i j
  · rw [← H.signal_design w, he]
    exact h.1.2
  · rw [← H.cubicFit_eq fit ω.1 w he]
    exact h.2 hh

end Setting

end Concentration
end Dense
end ReceiverTest
