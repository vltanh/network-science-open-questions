module

public import CliqueSubdivisions.ContactRatio
public import CliqueSubdivisions.Cyclic

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Contact

theorem bad_contact_limit (ζ : ℕ → ℝ) (hζ : ∀ᶠ n in atTop, 0 < ζ n)
    (hz : Tendsto ζ atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*ζ n^3 / Real.log n) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => prob (independent (ζ n / ((n:ℝ)*(1-Real.exp (-ζ n))+ζ n)))
      (fun S : EdgeSet n => ε*(n*ζ n) < ((badContact S).card:ℝ))) atTop (𝓝 0) := by
  have ha := relative ζ hζ hz hg (half_pos hε)
  have hc := cyclic_concentration ζ hζ hz hg 1 zero_lt_one
  have ht := ha.add hc
  rw [add_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop 0,hζ] with n hn hp
    exact prob_nonneg (Contact.weight_nonneg hn hp) _
  filter_upwards [eventually_gt_atTop 0,hζ] with n hn hp
  apply prob_add (Contact.weight_nonneg hn hp)
  intro S hs hb
  left
  unfold largeFraction at hb
  have he := le_of_not_gt hb
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [one_mul]
  apply lt_of_mul_lt_mul_left _ hε.le
  linarith only [hs,he]

end

end CliqueSubdivisions
