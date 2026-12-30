module

public import MayerRatios.EnergyRate

@[expose] public section

namespace MayerRatios.Variation

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g h : Space d → ℝ} {H A y t T : ℝ}

variable {p : ℝ → ℕ → ℝ} {ε : ℝ}

lemma lost_bounds (hp : Path p H A ε) (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : ℕ) :
    0 ≤ lostRate p H A t i ∧ lostRate p H A t i ≤ ε * (i:ℝ) * weighted (p t) i := by
  obtain ⟨b,hb,_,h₁,h₂⟩ := hp.rate t ht i
  rw [lostRate,hb.deriv]
  exact ⟨sub_nonneg.mpr h₁,h₂⟩

lemma finite_loss (hp : Path p H A ε) (hH : 0 ≤ H) (h₀ : HasSum (p 0) A)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) {N : ℕ} (hN : 3 < N) :
    ∃ b, HasDerivAt (fun s => ∑ i ∈ range N, p s i) b t ∧ b + lostRate p H A t 3 ≤ 0 := by
  choose D hD h₁ h₂ h₃ using hp.rate t ht
  refine ⟨_,HasDerivAt.fun_sum (u := range N) (fun i _ => hD i),?_⟩
  have hl := single_le_sum (f := lostRate p H A t)
    (fun i _ => (lost_bounds hp ht i).1) (mem_range.mpr hN)
  have ht' := Set.Ioo_subset_Icc_self ht
  have hu := mul_le_mul_of_nonneg_left
    ((join_cap (hp.nonneg t ht') N).trans
      (mul_le_mul_of_nonneg_right (forward_bound hp hH h₀ N t ht')
        (sum_nonneg fun i _ => mul_nonneg (by positivity) (hp.nonneg t ht' i)))) hH
  have he : ∑ i ∈ range N, lostRate p H A t i =
      H * (∑ i ∈ range N, join (p t) i) -
      ((∑ i ∈ range N, D i) + H*A*(∑ i ∈ range N, weighted (p t) i)) := by
    simp only [lostRate,fun i => (hD i).deriv,sum_sub_distrib,sum_add_distrib,← mul_sum]
  linarith only [hu,hl,he]

lemma fall (hp : Path p H A ε) (hH : 0 ≤ H) (h₀ : HasSum (p 0) A)
    (hT : T ∈ Set.Ioo (0:ℝ) 1) {K : ℝ}
    (hK : ∀ t ∈ Set.Ioo (0:ℝ) T, K * t^3 ≤ lostRate p H A t 3)
    {N : ℕ} (hN : 3 < N) :
    (∑ i ∈ range N, p T i) + K * T^4 / 4 ≤ A := by
  let W := fun s => (∑ i ∈ range N, p s i) + K*s^4/4
  have hcont : ContinuousOn W (Set.Icc 0 T) :=
    (continuousOn_finsetSum _ (fun i _ =>
      (hp.cont i).mono (Set.Icc_subset_Icc le_rfl hT.2.le))).add (by fun_prop)
  have hdiff (s) (hs : s ∈ interior (Set.Icc (0:ℝ) T)) :
      ∃ b, HasDerivAt W b s ∧ b ≤ 0 := by
    rw [interior_Icc] at hs
    obtain ⟨b,hb,h⟩ := finite_loss hp hH h₀ (t := s) ⟨hs.1,hs.2.trans hT.2⟩ hN
    have hr : HasDerivAt (fun u => K*u^4/4) (K*s^3) s := by
      convert ((((hasDerivAt_id' s).pow 4).const_mul K).div_const 4) using 1
      norm_num
      ring
    exact ⟨_,hb.fun_add hr,(add_le_add le_rfl (hK s hs)).trans h⟩
  have hanti : AntitoneOn W (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont ?_ ?_
    · intro s hs
      obtain ⟨_,hb,_⟩ := hdiff s hs
      exact hb.differentiableAt.differentiableWithinAt
    intro s hs
    obtain ⟨_,hb,h⟩ := hdiff s hs
    exact hb.deriv.trans_le h
  refine (hanti (Set.left_mem_Icc.mpr hT.1.le) (Set.right_mem_Icc.mpr hT.1.le) hT.1.le).trans ?_
  simpa only [W,zero_pow (show (4:ℕ) ≠ 0 by decide),mul_zero,zero_div,add_zero] using
    forward_bound hp hH h₀ N 0 (by simp)

end
end MayerRatios.Variation
