module

public import CliqueSubdivisions.ShortScaleBudget
public import CliqueSubdivisions.ShortScalePrice
public import CliqueSubdivisions.BareRegular

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Short

open Bare Scale

theorem scales {z : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop) :
    ∀ᶠ n in atTop, ∃ b T J : ℕ, ∃ lam τ ρ : ℝ,
      (2*(T:ℝ)+J+1) ≤ (1+12*δ)*reach n (z n) ∧
      ∀ A N K : ℕ, A ≤ (roots n (z n) δ+1)^2 →
      (1-δ/100)*surplusScale n (z n)/z n ≤ N →
      (N:ℝ) ≤ (1+δ/100)*surplusScale n (z n)/z n →
      (1-δ/100)*surplusScale n (z n)/2 ≤ K →
      (K:ℝ) ≤ 3*surplusScale n (z n) →
      Budget (roots n (z n) δ) A N K b T J lam τ ρ ∧
      price A N b T J lam τ ρ ≤ (surplusScale n (z n))^(-δ/3) := by
  filter_upwards [eventually_scales hδ hδ' hz hs hg] with n h
  let g := surplusScale n (z n)
  refine ⟨Scale.width g δ, depth g (z n) δ, bridge (z n), rate (z n) δ, δ,
    rare g (z n), h.path_length, ?_⟩
  intro A N K ha hn hn' hk hk'
  exact ⟨h.budget ha hn hn' hk hk', h.price_bound ha hn hn'⟩

end Short
end CliqueSubdivisions
