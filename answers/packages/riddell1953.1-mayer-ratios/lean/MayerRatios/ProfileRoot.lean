module

public import MayerRatios.ProfileRootLabels
public import MayerRatios.Bfs
public import MayerRatios.Transport
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace MayerRatios.Profile

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ} {f g : Space d → ℝ}

/-- In absolute coordinates the site factors are independent of the tree. -/
private lemma site_integral (t : Tree ι) (hf : Repulsive f) (hg : Gate g) :
    let w := fun z : (ι → Space d) × (ι → ℝ) => t.positioned f z * ∏ i, g (z.1 i)
    Integrable w (volume.prod (priorities ι)) ∧
      (∫ z, w z ∂volume.prod (priorities ι)) = mass f ^ Fintype.card ι * amount t f g := by
  have hm : Measurable (weight t f g) :=
    (t.weight_meas hf).mul (Finset.measurable_prod _ fun i _ =>
      hg.meas.comp (t.point_meas (some i)))
  have hr (z : ι → Tree.Draw d) : 0 ≤ weight t f g z ∧ weight t f g z ≤ 1 := by
    have hp : 0 ≤ ∏ i, checkSites t g z i := prod_nonneg fun _ _ => hg.nonneg _
    have hu : ∏ i, checkSites t g z i ≤ 1 :=
      prod_le_one₀ (fun _ _ => hg.nonneg _) fun _ _ => hg.le_one _
    exact ⟨mul_nonneg (t.weight_range hf z).1 hp,
      (mul_le_of_le_one_left hp (t.weight_range hf z).2).trans hu⟩
  simpa only [weight,checkSites,Tree.point_increments,pinned,Option.elim_some,
    Tree.positioned,amount,mul_assoc] using transportTest hf t _ hm hr

private lemma rooted_integral (hf : Repulsive f) (hg : Gate g) (n : ℕ) :
    (∫ Y : Fin n → Space d, (-1:ℝ)^n * connectedKernel (Fin n) f Y * ∏ i, g (Y i)) =
      mass f ^ n * ∑ t : Tree (Fin n), amount t f g := by
  have := prioritiesProbability (Fin n)
  have he : (∫ z : (Fin n → Space d) × (Fin n → ℝ),
      (-1:ℝ)^n * connectedKernel (Fin n) f z.1 * ∏ i, g (z.1 i)
      ∂volume.prod (priorities (Fin n))) =
      ∫ z, ∑ t : Tree (Fin n), t.positioned f z * ∏ i, g (z.1 i)
        ∂volume.prod (priorities (Fin n)) := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (prioritiesInjective (Fin n))] with z hp
    rw [penroseIdentity hf.even hp, Fintype.card_fin,tsum_fintype,← mul_assoc,← mul_pow,
      neg_mul_neg,one_mul,one_pow,one_mul,sum_mul]
  rw [integral_fun_fst (f := fun Y : Fin n → Space d =>
      (-1:ℝ)^n * connectedKernel (Fin n) f Y * ∏ i, g (Y i)),probReal_univ,one_smul,
    integral_finsetSum _ fun t _ => (site_integral t hf hg).1] at he
  simp_rw [(site_integral _ hf hg).2,Fintype.card_fin,← mul_sum] at he
  exact he

/-- The tree profile is the rooted connected integral in coordinates relative to x. -/
theorem weightedRoot {d : ℕ} {f v : Space d → ℝ} (hf : Repulsive f) (hv : Gate v)
    (x : Space d) (n : ℕ) :
    Front.atRoot f v x n = mass f ^ n * coefficient f (fun y => v (x+y)) n := by
  have hg : Gate (fun y => v (x+y)) :=
    ⟨hv.meas.comp (measurable_const.add measurable_id),fun _ => hv.nonneg _,fun _ => hv.le_one _⟩
  rw [Front.atRoot,coefficient,← mul_div_assoc,← rooted_integral hf hg n,
    ← integral_add_left_eq_self (fun Y : Fin n → Space d =>
      Front.pinnedK f x Y * ∏ i, v (Y i)) (fun _ => x)]
  simp only [Front.pinnedK,Pi.add_apply,add_sub_cancel_left]

end
end MayerRatios.Profile
