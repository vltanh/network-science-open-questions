module

public import MayerRatios.ZerosError
public import MayerRatios.ShiftedFailure

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Zeros

/-- A negative shifted square forces a positive density of nonreal zeros.
The factorization records multiplicities. The indicated zeros are confined to a compact
set disjoint from the real axis, in cubes of integer side length. -/
theorem nonrealZeros {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {m : ℕ} (c : Fin m → ℝ) (h : hankel (fun n => moment f (n+1)) m c < 0) :
    ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, z.im ≠ 0) ∧ ∃ a : ℝ, 0 < a ∧
      ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, ∃ ζ : Fin k → ℂ, ∃ G : ℂ → ℂ,
        Differentiable ℂ G ∧ (∀ z, gasSum f (cube d N) z = G z * ∏ i, (1 - z / ζ i)) ∧
        a * (N:ℝ)^d ≤ ((univ.filter (fun i => ζ i ∈ K)).card : ℝ) := by
  let a := -(hankel (fun n => moment f (n+1)) m c) / 4
  have ha : 0 < a := by unfold a; linarith only [h]
  obtain ⟨T,hT,hB⟩ := choose_size c ha
  obtain ⟨K,hK,hz,e,he,hk⟩ := count_score (R := (radius f)⁻¹) hT ha c
  refine ⟨K,hK,hz,e,he,?_⟩
  have hl := signed_limit hf m c
  have hh : hankel (fun n => moment f (n+1)) m c < -(3*a) := by unfold a; linarith only [h]
  filter_upwards [hl.eventually (gt_mem_nhds hh),eventually_gt_atTop 0] with N hN hP
  have hV : 0 < (N:ℝ)^d := by positivity
  obtain ⟨hZ,h₀,hg⟩ := entire_gas hf N
  obtain ⟨k,w,G,hG,hG₀,hF,hw,hc,hg'⟩ := local_factors hZ h₀ hV hT hg
  refine ⟨k,fun i => -(w i)⁻¹,G,hG,?_,?_⟩
  · intro z
    rw [hF]
    simp only [div_neg,div_inv_eq_mul,sub_neg_eq_add,mul_comm z]
  refine hk ((N:ℝ)^d) k w hc (reciprocal_bound hd hf hw hF) ?_
  rw [score_sum]
  refine (local_score c _ _ hT hV (compare_rates hd hf hP hT hG hG₀ hF hg')).trans ?_
  have hu := (div_lt_iff₀ hV).mp hN
  linarith only [hu,hB _ hV]

end
end MayerRatios
