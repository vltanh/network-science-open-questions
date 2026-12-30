module

public import MayerRatios.ZerosFactor

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric
open scoped ComplexConjugate

variable {s r T u : ℝ} {U : Set ℂ} {Z B : ℂ → ℂ}

def reflectZero (s : ℝ) (a z : ℂ) : ℂ := ((s:ℂ)^2 - conj a * z) / s

lemma boundary_norm (hs : 0 < s) (a z : ℂ) (hz : ‖z‖ = s) :
    ‖reflectZero s a z‖ = ‖z-a‖ := by
  have he : (s:ℂ)^2 - conj a * z = z * conj (z-a) := by
    rw [map_sub,mul_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,Complex.ofReal_pow,mul_comm z]
  rw [reflectZero,he,norm_div,norm_mul,Complex.norm_conj,hz,Complex.norm_real,
    Real.norm_of_nonneg hs.le,mul_div_cancel_left₀ _ hs.ne']

lemma origin_norm (hs : 0 < s) (a : ℂ) : ‖reflectZero s a 0‖ = s := by
  rw [reflectZero,mul_zero,sub_zero,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hs.le,pow_two,mul_div_cancel_left₀ _ hs.ne']

lemma jensen {k : ℕ} {a : Fin k → ℂ} {G : ℂ → ℂ}
    (hs : 0 < s) (hB : Differentiable ℂ B) (h₀ : B 0 = 1)
    (hG : Differentiable ℂ G) (hf : ∀ z, Z z = G z * ∏ i, (z-a i))
    (h : ∀ z, ‖z‖ ≤ s → B z ≠ 0 ∧ ‖Z z‖ ≤ ‖B z‖ * Real.exp T) :
    ‖G 0‖ * s^k ≤ Real.exp T := by
  let H := fun z => G z * (∏ i, reflectZero s (a i) z) / B z
  have hp : Differentiable ℂ (fun z => ∏ i, reflectZero s (a i) z) := by
    refine Differentiable.fun_finsetProd (fun i _ => ?_)
    unfold reflectZero
    fun_prop
  have hd : DifferentiableOn ℂ H (closure (closedBall (0:ℂ) s)) := by
    rw [isClosed_closedBall.closure_eq]
    exact (hG.mul hp).differentiableOn.div hB.differentiableOn fun z hz =>
      (h z (by simpa [mem_closedBall] using hz)).1
  have hu (z : ℂ) (hz : z ∈ frontier (closedBall (0:ℂ) s)) : ‖H z‖ ≤ Real.exp T := by
    have he : ‖z‖ = s := by simpa [mem_sphere] using frontier_closedBall_subset_sphere hz
    obtain ⟨hn,hz'⟩ := h z he.le
    rw [hf,norm_mul,norm_prod,mul_comm ‖B z‖] at hz'
    rw [show H z = _ from rfl,norm_div,norm_mul,norm_prod,div_le_iff₀ (norm_pos_iff.mpr hn)]
    simp only [boundary_norm hs _ z he]
    exact hz'
  have hv := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hd.diffContOnCl
    hu (subset_closure (mem_closedBall_self hs.le))
  simpa only [H,h₀,div_one,norm_mul,norm_prod,origin_norm hs,prod_const,card_univ,Fintype.card_fin]
    using hv

/-- A zero count from a quotient bound on the larger disk. -/
lemma diskCount (hr : 0 < r) (hrs : r < s) (hU : ∀ z ∈ U, ‖z‖ ≤ r)
    (hZ : Z 0 = 1) (hB : Differentiable ℂ B) (h₀ : B 0 = 1)
    (h : ∀ z, ‖z‖ ≤ s → B z ≠ 0 ∧ ‖Z z‖ ≤ ‖B z‖ * Real.exp T)
    (hc : zerosAtLeast Z U u) : u * Real.log (s/r) ≤ T := by
  obtain ⟨k,hk,a,ha,G,hG,hf⟩ := hc
  have hn : 1 ≤ ‖G 0‖ * r^k := by
    have he := congrArg norm ((hf 0).symm.trans hZ)
    rw [norm_one,norm_mul,norm_prod] at he
    rw [← he]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod₀ (s:=univ) (fun i _ => norm_nonneg ((0:ℂ)-a i))
        (fun i _ => (show ‖(0:ℂ)-a i‖ ≤ r by simpa using hU _ (ha i))))
  have hs := hr.trans hrs
  have hj := jensen hs hB h₀ hG hf h
  have hb : (s/r)^k ≤ Real.exp T := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    calc
      _ ≤ ‖G 0‖ * r^k * s^k := le_mul_of_one_le_left (by positivity) hn
      _ = (‖G 0‖ * s^k) * r^k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hj (by positivity)
  have hl := Real.log_le_log (by positivity) hb
  rw [Real.log_pow,Real.log_exp] at hl
  exact (mul_le_mul_of_nonneg_right hk (Real.log_pos ((one_lt_div hr).mpr hrs)).le).trans hl

end
end MayerRatios.Front
