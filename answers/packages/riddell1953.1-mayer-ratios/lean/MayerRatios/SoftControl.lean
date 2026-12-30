module

public import MayerRatios.SoftControlSeries

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi Polydisk

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- Normal convergence on any fixed polydisk for sufficiently close interactions. -/
theorem control (hb : b ∈ Set.Icc (3:ℝ) 6) (hM : 1 ≤ M) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Law f → distance b f < δ → Control b M ε f := by
  let R := M+1
  have hr : M < R := lt_add_one M
  obtain ⟨q,hq,hu,hd,hc⟩ := choose_ratio R he
  refine ⟨min q (q^2/(scale R)^2),lt_min hq (by unfold scale; positivity),?_⟩
  intro f hf ht
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  have h : Estimate f R q :=
    ⟨hf,hM.trans hr.le,hq,hu,hd,(short_le_distance hf b).trans h₂.le⟩
  refine ⟨fun _ _ hs hz => h.summable (hs.trans hr.le) (hz.trans hr.le),?_,?_,?_,?_⟩
  · intro g s hs hg ha
    exact h.analytic (g := id) analyticAt_id ha (hs.trans_lt hr) (hg.trans_lt hr)
  · intro s z hs hz
    exact h.analytic (g := fun _ => s) (j := id) analyticAt_const analyticAt_id
      (hs.trans_lt hr) (hz.trans_lt hr)
  · intro s z hs hz
    exact (h.close hb h₁.le (hs.trans hr.le) (hz.trans hr.le)).trans hc
  intro x y hx hy
  exact h.real (hx.trans hr.le) (hy.trans hr.le)

end
end MayerRatios.Soft
