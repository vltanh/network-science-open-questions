module

public import CliqueSubdivisions.BareCliqueRoute
public import CliqueSubdivisions.BareCliqueTails

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

/-- Expected number of entries of size at least d in a Poisson degree model. -/
def Λ (n : ℕ) (z : ℝ) (d : ℕ) : ℝ := n * tail z d

theorem cap_router (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) (hp : TightProfiles w z) :
    Tendsto (fun n => prob (w n)
      (fun S => ¬ ∃ L, Nonempty (Router (host S) (cap n (z n)) L))) atTop (𝓝 0) := by
  have hc : Tendsto (fun n => (cap n (z n):ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp (cap_grows hg))
  have hl : Tendsto (fun n => 256/((cap n (z n):ℝ)+1)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hc)
  have hu := (ready_prob z w hz hs hg hw hp).add hl
  rw [add_zero] at hu
  have hb := band_eventually hz hs hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hw, hb] with n h b
    exact prob_nonneg (h.law b).nonneg _
  filter_upwards [hw, hb, (cap_grows hg).eventually (eventually_ge_atTop 4)] with n h b hB
  exact cap_router_le hB (w n) (h.law b)

theorem clique_supply (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) (hp : TightProfiles w z) :
    Tendsto (fun n => prob (w n) (fun S => ∀ d : ℕ, 3 ≤ d →
      (occurs (⊤ : SimpleGraph (Fin (d+1))) S ↔ hubs d (d+1) S))) atTop (𝓝 1) := by
  have he := ((cap_router z w hz hs hg hw hp).add (cap_degree_prob z w hz hs hg hw)).const_sub 1
  rw [add_zero, sub_zero] at he
  have hb := band_eventually hz hs hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · filter_upwards [hw, hb] with n h b
    have hl := h.law b
    apply sub_le_comm.mp
    rw [← prob_not hl.total]
    refine prob_add hl.nonneg fun S hf hr => ?_
    by_contra hm
    exact hf (routed_cliques (not_not.mp hr) hm)
  filter_upwards [hw, hb] with n h b
  exact prob_one (h.law b).nonneg (h.law b).total _

theorem uniform_clique (z : ℕ → ℝ) (w : ∀ n, EdgeSet n → ℝ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hs : Tendsto z atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (n:ℝ)*z n^3) atTop atTop)
    (hw : ∀ᶠ n in atTop, AtParameter n (z n) (w n)) (hp : TightProfiles w z) :
    ∀ d : ℕ → ℕ, (∀ n, 3 ≤ d n) →
      Tendsto (fun n => prob (w n) (occurs (⊤ : SimpleGraph (Fin (d n + 1)))) -
        tail (Λ n (z n) (d n)) (d n + 1)) atTop (𝓝 0) := by
  intro d hd
  have h₁ := (clique_supply z w hz hs hg hw hp).const_sub 1
  have h₂ := ((supply_three z w hz hs hg hw hp).sub (poisson_three z hz hs hg)).abs
  have h₃ := (full_histogram z w hz hs hw).const_mul 2
  have hu := h₁.add (h₂.add h₃)
  rw [sub_self, abs_zero, mul_zero, add_zero, add_zero] at hu
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hw, band_eventually hz hs hg] with n h b
  exact clique_tail_bound (w n) (h.law b) b.pos (hd n)

end Bare
end CliqueSubdivisions
