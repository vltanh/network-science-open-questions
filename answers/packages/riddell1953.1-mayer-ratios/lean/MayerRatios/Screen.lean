module

public import MayerRatios.Shifted
public import MayerRatios.CompareSeries
public import MayerRatios.Cycle

@[expose] public section

namespace MayerRatios.Away

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open PowerSeries Compare

variable {d : ℕ} {f : Space d → ℝ}

lemma shift_gate (hf : Repulsive f) (b : Space d) : Gate (shifted f b) :=
  ⟨hf.meas.comp (measurable_id.add_const _),fun _ => hf.nonneg _,fun _ => hf.le_one _⟩

lemma plain_rates (hf : Repulsive f) : LogRates (rooted f) (plain f) := by
  rw [←Test.gated_one]
  exact Test.rates hf Test.unit_gate

lemma plain_nonneg (hf : Repulsive f) (n : ℕ) : 0 ≤ plain f n :=
  Test.rate_nonneg hf Test.unit_gate n

private lemma screen {U V L P R A : ℝ⟦X⟧} (hU : Nonneg U) (hA : Nonneg A)
    (hV : V = 1 + X * A * U)
    (hL : d⁄dX U = L * U) (hP : d⁄dX V = P * V)
    (hl : Nonneg (L - (R+P))) :
    Nonneg (L - R * V) := by
  have hv : Nonneg V := hV.symm ▸ (nonneg_one.add ((nonneg_X.mul hA).mul hU))
  have eq : P * V = X * A * d⁄dX U + U * d⁄dX (X * A) := by
    rw [← hP,hV,map_add,derivative_one,zero_add,derivative.leibniz,smul_eq_mul,smul_eq_mul]
  have eq' : L - R * V = (L - (R+P)) * V + U * d⁄dX (X * A) := by
    rw [sub_mul,add_mul,eq,hL,hV]
    ring
  rw [eq']
  exact (hl.mul hv).add (hU.mul (nonneg_X.mul hA).deriv)

lemma screen_bound (hd : 0 < d) (hf : Repulsive f) (b : Space d)
    (loss : ∀ n, escape f b n + Test.rate f (shifted f b) n ≤ plain f n) (n : ℕ) :
    convolution (escape f b) (gated f (shifted f b)) n ≤ plain f n := by
  have hg := shift_gate hf b
  obtain ⟨A,hA,_,h⟩ := gateRenewal hf hg
  have hu := nonneg_mk (fun n => zero_le_one.trans ((growthBounds hd hf).2.2.1 n).1)
  have hl : Nonneg (mk (plain f) - (mk (escape f b) + mk (Test.rate f (shifted f b)))) := by
    intro j
    rw [map_sub,map_add,coeff_mk,coeff_mk,coeff_mk]
    exact sub_nonneg.mpr (loss j)
  have hs := screen hu (nonneg_mk hA) (series_renewal h) (series_logRate (plain_rates hf))
    (series_logRate (Test.rates hf hg)) hl n
  rw [map_sub,series_mul,coeff_mk,coeff_mk] at hs
  exact sub_nonneg.mp hs

def overlap (f : Space d → ℝ) (b : Space d) := (∫ x, f x * f (x+b)) / mass f

lemma test_lower (hd : 0 < d) (hf : Repulsive f) (b : Space d) (n : ℕ) :
    overlap f b * rooted f n ≤ gated f (shifted f b) (n+1) := by
  obtain ⟨A,hA,he,h⟩ := gateRenewal hf (shift_gate hf b)
  rw [h.2 n,convolution]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i => A i * rooted f (n-i))
    (fun i _ => mul_nonneg (hA i) (zero_le_one.trans ((growthBounds hd hf).2.2.1 _).1))
    (mem_range.mpr (Nat.succ_pos n)))
  rw [he,Nat.sub_zero]
  rfl

end
end MayerRatios.Away
