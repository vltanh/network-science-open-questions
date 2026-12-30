module

public import MayerRatios.ConcaveSplitPerturb

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Split
open scoped Classical
noncomputable section

/-- At a change of ratio, a two-sided perturbation can keep one Fourier value fixed. -/
theorem splitWeights {n : ℕ} {w : ℕ → ℝ} (hw : Weights n w) (y : ℝ) :
    Block n w ∨ ∃ d : ℕ → ℝ, (∃ i < n, d i ≠ 0) ∧ wave n d y = 0 ∧
      Weights n (w+d) ∧ Weights n (w-d) := by
  by_cases h : Block n w
  · exact Or.inl h
  obtain ⟨k,hk⟩ := turn hw h
  obtain ⟨p,hp,hz⟩ := kernel n w k y
  have hc : Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:ℝ)
  have ht := nearby hw hk p
  have hb := (ht.and (hc.eventually ht)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht' : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,h₁,h₂⟩ := (ht'.and hb).exists
  refine Or.inr ⟨direction w k (a • p),nonzero hw hk (smul_ne_zero ha.ne' hp),?_,?_,?_⟩
  · change Split.probe n w k y (a • p) = 0
    change Split.probe n w k y p = 0 at hz
    rw [map_smul,hz,smul_zero]
  · have he : w + direction w k (a • p) = perturb w k p a := by
      funext i
      rw [Pi.add_apply,direction_smul]
      unfold perturb factor direction
      ring
    exact he.symm ▸ h₁
  · have he : w - direction w k (a • p) = perturb w k p (-a) := by
      funext i
      rw [Pi.sub_apply,direction_smul]
      unfold perturb factor direction
      ring
    exact he.symm ▸ h₂

end
end MayerRatios.Concave
