module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

namespace Dyadic

/-- Time grid with sixteen children per cell. -/
def node (n j : ℕ) : ℝ≥0 := ⟨(j:ℝ)/16^n, by positivity⟩

def error (n : ℕ) := (1/2:ℝ)^n

def price (n : ℕ) := Real.exp (-(4:ℝ)^n/2)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℝ≥0 → Ω → ℝ}

theorem one_side (h : IsPreBrownianReal X μ) {s t : ℝ≥0} {n : ℕ}
    (hst : dist s t ≤ 1/16^n) :
    μ.real {ω | error n ≤ X s ω - X t ω} ≤ price n := by
  have hg := h.hasLaw_sub s t
  have hi : Integrable (fun ω => Real.exp ((8:ℝ)^n * (X s - X t) ω)) μ := by
    rw [← mgf_pos_iff, mgf_gaussianReal hg]
    exact Real.exp_pos _
  refine (measure_ge_le_exp_mul_mgf (error n) (by positivity) hi).trans ?_
  rw [mgf_gaussianReal hg, coe_nndist, zero_mul, zero_add, ← Real.exp_add, price,
    Real.exp_le_exp, error]
  rw [NNReal.dist_eq] at hst
  have hv := mul_le_mul_of_nonneg_right hst (sq_nonneg ((8:ℝ)^n))
  have he : (1:ℝ)/16^n * (8^n)^2 = 4^n := by
    rw [← one_pow (n := n) (M := ℝ), ← div_pow, ← pow_mul, mul_comm n, pow_mul, ← mul_pow]
    norm_num
  have he' : -(8:ℝ)^n * (1/2)^n = -4^n := by
    rw [neg_mul, ← mul_pow]
    norm_num
  rw [he] at hv
  rw [he', Real.dist_eq]
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right hv (by norm_num))).trans_eq (by ring)

theorem either_side (h : IsPreBrownianReal X μ) {s t : ℝ≥0} {n : ℕ}
    (hst : dist s t ≤ 1/16^n) :
    μ.real {ω | error n < dist (X s ω) (X t ω)} ≤ 2 * price n := by
  let E (u v : ℝ≥0) := {ω | error n ≤ X u ω - X v ω}
  have he : {ω | error n < dist (X s ω) (X t ω)} ⊆ E s t ∪ E t s := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.dist_eq, lt_abs] at hω
    exact hω.imp le_of_lt (fun hv => by change error n ≤ X t ω - X s ω; linarith)
  rw [two_mul]
  exact (measureReal_mono he).trans ((measureReal_union_le _ _).trans
    (add_le_add (one_side h hst) (one_side h ((dist_comm _ _).le.trans hst))))

theorem summable_price : Summable fun n : ℕ => (16:ℝ)^n * price n := by
  have h4 : ∀ n : ℕ, 2 ≤ n → 4*n ≤ (4:ℝ)^n/2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ, Nat.cast_succ]
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have he : 16 * Real.exp (-4) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_mul]
    have h1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
    have h2 : (2:ℝ)^4 < Real.exp 1 ^ 4 := by gcongr
    rw [← Real.exp_natCast_mul] at h2
    norm_num at h2
    exact h2
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by positivity) he)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [price, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, ← Real.exp_natCast_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h4 n hn])) (by positivity)

theorem eventually_fine (h : IsPreBrownianReal X μ) (s t : ℕ → ℕ → ℝ≥0) (K : ℕ)
    (hst : ∀ n j, dist (s n j) (t n j) ≤ 1/16^n) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j < K * 16^n,
      dist (X (s n j) ω) (X (t n j) ω) ≤ error n := by
  let A (n j : ℕ) := {ω | error n < dist (X (s n j) ω) (X (t n j) ω)}
  let E n := ⋃ j ∈ range (K * 16^n), A n j
  have hE : Summable (fun n => μ.real (E n)) := by
    apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _ (summable_price.mul_left ((K:ℝ) * 2))
    intro n
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (fun j _ =>
      either_side h (hst n j))).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have hf : ∑' n, μ (E n) ≠ ∞ := by
    have he := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hE
    simp only [ofReal_measureReal (measure_ne_top _ _)] at he
    rw [← he]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hf] with ω hω
  filter_upwards [hω] with n hn j hj
  exact le_of_not_gt fun h' => hn (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,h'⟩)

def Good (f : ℝ≥0 → ℝ) := ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ j < K * 16^n,
  dist (f (node n j)) (f (node n (j+1))) ≤ error n

theorem ae_good (h : IsPreBrownianReal X μ) : ∀ᵐ ω ∂μ, Good (fun s => X s ω) := by
  refine ae_all_iff.mpr fun K => eventually_fine h node (fun n j => node n (j+1)) K ?_
  intro n j
  rw [NNReal.dist_eq]
  change |(j:ℝ)/16^n - ((j+1:ℕ):ℝ)/16^n| ≤ _
  rw [Nat.cast_add, Nat.cast_one, ← sub_div, show (j:ℝ)-(j+1) = -1 by ring, abs_div, abs_neg, abs_one,
    abs_of_nonneg (show (0:ℝ) ≤ 16^n by positivity)]

end Dyadic

end Wiener
end Entrance
