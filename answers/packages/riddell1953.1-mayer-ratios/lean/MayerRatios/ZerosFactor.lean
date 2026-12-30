module

public import MayerRatios.Defs
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

namespace MayerRatios.Zeros

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Factor

open Metric

lemma factor_lower {T : ℝ} {a z : ℂ} (ha : a ≠ 0) (haT : ‖a‖ ≤ 2 * T)
    (hz : ‖z‖ = 6 * T) : 2 ≤ ‖1 + -a⁻¹ * z‖ := by
  have he : 1 + -a⁻¹ * z = -(z-a) / a := by
    field_simp
    ring
  rw [he, norm_div, norm_neg, le_div_iff₀ (norm_pos_iff.mpr ha)]
  exact le_trans (by linarith : 2 * ‖a‖ ≤ ‖z‖ - ‖a‖) (norm_sub_norm_le z a)

/-- Removing a zero of the inner disk halves the bound throughout the outer disk. -/
lemma divide {G : ℂ → ℂ} (hG : Differentiable ℂ G) (h₀ : G 0 = 1)
    {T B : ℝ} (hB : ∀ z, ‖z‖ ≤ 6 * T → ‖G z‖ ≤ B)
    {a : ℂ} (ha : G a = 0) (haT : ‖a‖ ≤ 2 * T) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ H 0 = 1 ∧
      (∀ z, G z = H z * (1 + -a⁻¹ * z)) ∧
      (∀ z, ‖z‖ ≤ 6 * T → ‖H z‖ ≤ B / 2) := by
  have hne : a ≠ 0 := fun h => one_ne_zero (h₀.symm.trans (h ▸ ha))
  let H : ℂ → ℂ := fun z => -a * dslope G a z
  have hd : Differentiable ℂ (dslope G a) := fun z =>
    ((hG.analyticAt z).dslope a).differentiableAt
  have hH : Differentiable ℂ H := hd.const_mul _
  have he (z : ℂ) : G z = H z * (1 + -a⁻¹ * z) := by
    have hs := sub_smul_dslope G a z
    rw [smul_eq_mul, ha, sub_zero] at hs
    rw [← hs]
    unfold H
    field_simp
    ring
  have hH₀ : H 0 = 1 := by simpa using (he 0).symm.trans h₀
  refine ⟨H, hH, hH₀, he, fun z hz => ?_⟩
  have hm : z ∈ closedBall (0:ℂ) (6*T) := by simpa [mem_closedBall] using hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    hH.diffContOnCl ?_ (subset_closure hm)
  intro x hx
  have hx' : ‖x‖ = 6*T := by
    simpa [mem_sphere] using frontier_closedBall_subset_sphere hx
  have hu := hB x hx'.le
  rw [he, norm_mul] at hu
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((mul_le_mul_of_nonneg_left (factor_lower hne haT hx') (norm_nonneg _)).trans hu)

/-- Possible lengths of a factor list with the corresponding maximum modulus bound. -/
def lengths (Z : ℂ → ℂ) (V T : ℝ) : Set ℕ :=
  {k | ∃ w : Fin k → ℂ, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ G 0 = 1 ∧
    (∀ z, Z z = G z * ∏ i, (1 + w i * z)) ∧
    (∀ i, w i ≠ 0 ∧ ‖-(w i)⁻¹‖ ≤ 2*T) ∧
    ∀ z, ‖z‖ ≤ 6*T → ‖G z‖ ≤ Real.exp (6*V*T) / 2^k}

lemma count {Z : ℂ → ℂ} {V T : ℝ} (hT : 1 ≤ T) {k : ℕ} (hk : k ∈ lengths Z V T) :
    (k:ℝ) * Real.log 2 ≤ 6 * V * T := by
  obtain ⟨_,G,_,h₀,_,_,hB⟩ := hk
  have h := hB 0 (by rw [norm_zero]; linarith)
  rw [h₀, norm_one, le_div_iff₀ (by positivity), one_mul] at h
  have hl := Real.log_le_log (by positivity) h
  rwa [Real.log_pow, Real.log_exp] at hl

lemma base {Z : ℂ → ℂ} (hZ : Differentiable ℂ Z) (h₀ : Z 0 = 1)
    {V T : ℝ} (hV : 0 < V) (h : ∀ z, ‖Z z‖ ≤ Real.exp (V * ‖z‖)) :
    0 ∈ lengths Z V T := by
  refine ⟨fun _ => 1, Z, hZ, h₀, fun z => by simp, fun i => Fin.elim0 i, ?_⟩
  intro z hz
  rw [pow_zero, div_one]
  exact (h z).trans (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hz hV.le).trans_eq
    (by ring)))

lemma extend {Z G : ℂ → ℂ} {V T : ℝ} {k : ℕ} {w : Fin k → ℂ}
    (hG : Differentiable ℂ G) (h₀ : G 0 = 1)
    (he : ∀ z, Z z = G z * ∏ i, (1 + w i * z))
    (hw : ∀ i, w i ≠ 0 ∧ ‖-(w i)⁻¹‖ ≤ 2*T)
    (hB : ∀ z, ‖z‖ ≤ 6*T → ‖G z‖ ≤ Real.exp (6*V*T) / 2^k)
    {a : ℂ} (ha : G a = 0) (haT : ‖a‖ ≤ 2*T) :
    k+1 ∈ lengths Z V T := by
  obtain ⟨H,hH,hH₀,hq,hb⟩ := divide hG h₀ hB ha haT
  have hne : a ≠ 0 := fun h => one_ne_zero (h₀.symm.trans (h ▸ ha))
  refine ⟨Fin.cons (-a⁻¹) w, H, hH, hH₀, ?_, ?_, ?_⟩
  · intro z
    rw [he, hq, mul_assoc, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using And.intro hne haT
    · simpa using hw j
  · intro z hz
    rw [pow_succ, ← div_div]
    exact hb z hz

end Factor

open Factor

/-- Removal of all zeros in a disk by successive division, with the count controlled
by the maximum modulus on a larger circle. -/
theorem local_factors {Z : ℂ → ℂ} (hZ : Differentiable ℂ Z) (h₀ : Z 0 = 1)
    {V T : ℝ} (hV : 0 < V) (hT : 1 ≤ T) (h : ∀ z, ‖Z z‖ ≤ Real.exp (V * ‖z‖)) :
    ∃ k : ℕ, ∃ w : Fin k → ℂ, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ G 0 = 1 ∧
      (∀ z, Z z = G z * ∏ i, (1 + w i * z)) ∧ (∀ i, w i ≠ 0) ∧
      (k:ℝ) * Real.log 2 ≤ 6 * V * T ∧
      ∀ z, ‖z‖ < 2 * T → G z ≠ 0 ∧ ‖G z‖ ≤ Real.exp (6 * V * T) := by
  have hn : (lengths Z V T).Nonempty := ⟨0, base hZ h₀ hV h⟩
  have hb : BddAbove (lengths Z V T) := by
    refine ⟨⌊6*V*T / Real.log 2⌋₊, fun k hk => ?_⟩
    exact Nat.le_floor ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
      (Factor.count hT hk))
  let k := sSup (lengths Z V T)
  have hk : k ∈ lengths Z V T := Nat.sSup_mem hn hb
  have hc := Factor.count hT hk
  obtain ⟨w,G,hG,hG₀,he,hw,hB⟩ := hk
  have hfree (z : ℂ) (hz : ‖z‖ ≤ 2*T) : G z ≠ 0 := by
    intro hzero
    have hm : k+1 ≤ k := le_csSup hb (Factor.extend hG hG₀ he hw hB hzero hz)
    exact (Nat.lt_irrefl k) hm
  refine ⟨k,w,G,hG,hG₀,he,fun i => (hw i).1,hc,fun z hz => ⟨hfree z hz.le,?_⟩⟩
  exact (hB z (by linarith)).trans
    (div_le_self (Real.exp_pos _).le (one_le_pow₀ (by norm_num)))

end
end MayerRatios.Zeros
