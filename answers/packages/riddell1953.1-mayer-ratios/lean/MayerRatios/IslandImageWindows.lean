module

public import MayerRatios.IslandImageSite

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Affine

lemma u_limit : Tendsto u atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop h

lemma left_limit (p : ℝ × ℝ) : Tendsto (fun m => (attach m p).1) atTop (𝓝 p.1) := by
  simpa [attach] using ((u_limit.const_add 1).mul_const p.1)

lemma right_limit (p : ℝ × ℝ) : Tendsto (fun m => (attach m p).2) atTop (𝓝 p.1) := by
  simpa [attach] using (left_limit p).add ((u_limit.pow 2).mul_const p.2)

lemma disjoint_of_lt {p q : ℝ × ℝ} (hp : p.1 < q.1) :
    ∀ᶠ m in atTop, Disjoint (window (attach m p)) (window (attach m q)) := by
  filter_upwards [(right_limit p).eventually_lt (left_limit q) hp] with m hm
  refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
  exact (not_lt_of_ge hx'.1) (hx.2.trans hm)

lemma disjoint_windows {p q : ℝ × ℝ} (hp : p.1 ≠ q.1) :
    ∀ᶠ m in atTop, Disjoint (window (attach m p)) (window (attach m q)) := by
  rcases hp.lt_or_gt with h|h
  · exact disjoint_of_lt h
  · exact (disjoint_of_lt h).mono fun _ hd => hd.symm

lemma disjoint_region {p : ℝ × ℝ} {A : Sites} (hp : p.1 ∉ A.map Prod.fst) :
    ∀ᶠ m in atTop, Disjoint (window (attach m p)) (region (A.map (attach m))) := by
  have h : ∀ᶠ m in atTop, ∀ q ∈ A, Disjoint (window (attach m p)) (window (attach m q)) := by
    apply (eventually_all_finite A.finite_toSet).mpr
    intro q hq
    exact disjoint_windows (fun he => hp (List.mem_map.mpr ⟨q, hq, he.symm⟩))
  filter_upwards [h] with m hm
  refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
  obtain ⟨a, ha, hxa⟩ := hx'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  exact Set.disjoint_left.mp (hm q hq) hx hxa

lemma region_cons (p : ℝ × ℝ) (A : Sites) : region (p :: A) = window p ∪ region A := by
  ext x
  simp [region, window]

end Affine

end
end MayerRatios.Rods.Islands
