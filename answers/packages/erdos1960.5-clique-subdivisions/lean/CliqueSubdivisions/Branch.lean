module

public import CliqueSubdivisions.BranchShuffle

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms Branch

theorem router_bound (B k n : ℕ) (hB : 4 ≤ B) (hk : 65536*(B+1)^4 ≤ k)
    (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hc : ∀ S T, S.card = T.card → w S = w T) :
    prob w (fun S => ready B k S ∧ ¬ ∃ L, Nonempty (Router (host S) B L)) ≤
      16777216 * ((B:ℝ)+1)^6 / k := by
  have h : prob w (failure B k) ≤ 16 * risk B k :=
    event_probability (risk_nonneg B k) w hw hw₁ hc
      (fun _ h => ⟨h.1.2.1,h.1.2.2.1⟩)
      (fun _ _ v _ h hs => shuffle_bound hk v h.1 hs)
  refine h.trans ?_
  rw [risk,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

end

end CliqueSubdivisions.Bare
