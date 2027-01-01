module

public import CliqueSubdivisions.GrowingSteps
public import CliqueSubdivisions.Growth

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

open MeasureTheory ProbabilityTheory

lemma demand_small {D : ℕ} {b : ℕ → ℕ} {α : ℝ}
    (hα : α ≤ 1/(2*((D:ℝ)+1))) (h : ∀ᶠ n in atTop, b n ≤ ⌊(n:ℝ)^α⌋₊) :
    Tendsto (fun n => (b n:ℝ)^(D+1)/n) atTop (𝓝 0) := by
  have ha := (le_div_iff₀ (by positivity)).mp hα
  have hs := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hs
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn'
  have he : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hu := (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  calc
    _ ≤ ((n:ℝ)^α)^(D+1)/(n:ℝ) := by gcongr
    _ = (n:ℝ)^(α*((D:ℝ)+1)-1) := by
      rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_add,Nat.cast_one,
        Real.rpow_sub_one (by linarith)]
    _ ≤ (n:ℝ)^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le he (by linarith)

/-- Normal limit for the actual first occurrence with increasing demand.
See `ext:grow`. -/
theorem growing_normal (D : ℕ) (hD : 4 ≤ D) (α : ℝ) (hα : 0 < α)
    (hmax : α ≤ min (1/(2*((D:ℝ)+1))) (((D:ℝ)-3)/(512*D))) (k : ℕ → ℕ)
    (H : ∀ n, SimpleGraph (Fin (k n))) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hg : ∀ᶠ n in atTop, k n ≤ ⌊(n:ℝ)^α⌋₊ ∧ (∀ i, 2 ≤ deg (H n) i) ∧
      (∀ i, deg (H n) i ≤ D) ∧ demand (H n) D = b n) (x : ℝ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n => ∃ m,
      arrives (occurs (H n)) π m ∧ growthScale n D (b n) m ≤ x)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  refine growing_subdivision_limit D hD k H b hb (demand_small (le_min_iff.mp hmax).1 ?_) ?_ x
  · filter_upwards [hg] with n hn
    rw [← hn.2.2.2]
    exact le_trans (by simpa [demand] using
      (card_le_univ (univ.filter fun i => D ≤ deg (H n) i))) hn.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (first_growing_steps D hD α hα hmax)
    tendsto_const_nhds ?_ (Eventually.of_forall fun n => prob_one uniform_nonneg (uniform_sum _) _)
  filter_upwards [hg,hb.eventually (eventually_gt_atTop 0)] with n hn hpos
  refine prob_mono uniform_nonneg fun π hπ => ?_
  rw [← hn.2.2.2] at hpos ⊢
  exact hπ _ hn.1 _ hn.2.1 hn.2.2.1 hpos

end Arrival
end CliqueSubdivisions
