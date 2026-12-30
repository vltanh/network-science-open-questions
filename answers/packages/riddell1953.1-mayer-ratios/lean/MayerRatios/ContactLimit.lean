module

public import MayerRatios.Canonical
public import MayerRatios.HotLimit

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

lemma blockSize_tendsto : Tendsto blockSize atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (show 0 < (1/27:ℝ) by norm_num))

lemma blockSize_pow (k : ℕ) : blockSize ((k:ℝ)^27) = k := by
  rw [blockSize,show (1/27:ℝ) = ((27:ℕ):ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (by decide),Nat.floor_natCast]

lemma boundaryCost_tendsto (C : ℝ) : Tendsto (boundaryCost C) atTop (𝓝 0) :=
  HotLimit.log_error_decay C 2

/-- The lower and upper contact bounds imply the common finite pressure constant. -/
theorem pressureConstant (hc : ContactBounds) :
    ∃ γ : ℝ, Tendsto gain atTop (𝓝 γ) ∧ Tendsto excess atTop (𝓝 γ) := by
  obtain ⟨C,hC,hp,hu⟩ := hc
  obtain ⟨K,hK⟩ := eventually_atTop.mp hp
  let S := {x : ℝ | ∃ k ≥ K, x = gain k - boundaryCost C k}
  have hn : S.Nonempty := ⟨_,K,le_rfl,rfl⟩
  have hb : BddAbove S := by
    refine ⟨C,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact (sub_le_self _ (by unfold boundaryCost; positivity)).trans (hK k hk).1
  let γ := sSup S
  have hmax (k : ℕ) (hk : K ≤ k) : gain k ≤ γ + boundaryCost C k :=
    sub_le_iff_le_add.mp (le_csSup hb ⟨k,hk,rfl⟩)
  have he : Tendsto excess atTop (𝓝 γ) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨x,⟨k,hk,rfl⟩,hx⟩ := exists_lt_of_lt_csSup hn ha
      exact ((hK k hk).2).mono (fun _ he => hx.trans_le he)
    intro b hb
    have hz : Tendsto (fun t => γ + boundaryCost C (blockSize t) +
        boundaryCost C (blockSize t)) atTop (𝓝 γ) := by
      have ht := (boundaryCost_tendsto C).comp blockSize_tendsto
      simpa using ((tendsto_const_nhds (x := γ)).add ht).add ht
    filter_upwards [hu,blockSize_tendsto.eventually (eventually_ge_atTop K),
      hz.eventually (gt_mem_nhds hb)] with t ht hk hlt
    exact lt_of_le_of_lt (ht.trans (add_le_add_left (hmax _ hk) _)) hlt
  refine ⟨γ,?_,he⟩
  have ht : Tendsto (fun k : ℕ => (k:ℝ)^27) atTop atTop :=
    (tendsto_pow_atTop (by decide : 27 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun k : ℕ => excess ((k:ℝ)^27) - boundaryCost C k) atTop (𝓝 γ) := by
    simpa using (he.comp ht).sub (boundaryCost_tendsto C)
  have hhi : Tendsto (fun k => γ + boundaryCost C k) atTop (𝓝 γ) := by
    simpa using (boundaryCost_tendsto C).const_add γ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [ht.eventually hu] with k hk
    rw [blockSize_pow] at hk
    exact sub_le_iff_le_add.mpr hk
  exact (eventually_ge_atTop K).mono (fun _ hk => hmax _ hk)

end
end MayerRatios
