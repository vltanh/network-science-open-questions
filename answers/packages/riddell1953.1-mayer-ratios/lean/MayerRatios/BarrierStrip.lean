module

public import MayerRatios.BarrierPositive
public import MayerRatios.BarrierTranslate
public import MayerRatios.BarrierDom

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric
open scoped ComplexConjugate

variable {κ : Fluid} {r a R : ℝ} {P : ℂ → ℂ}

def realRoot (κ : Fluid) (a R : ℝ) (P : ℂ → ℂ) :=
  ∀ x : ℝ, (x:ℂ) ∈ ball (a:ℂ) R →
    (P x).im = 0 ∧ 0 < (P x).re ∧ κ.H x (P x) = 0

lemma disk_pos (ha : R < a) {x : ℝ} (hx : (x:ℂ) ∈ ball (a:ℂ) R) : 0 < x := by
  rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hx
  linarith only [ha,(abs_lt.mp hx).1]

lemma diameter
    (hl : κ.Laplace) (ha : R < a) (hP : realRoot κ a R P)
    {x : ℝ} (hx : (x:ℂ) ∈ ball (a:ℂ) R) :
    Tendsto (fun L : ℝ => Real.log ‖κ.Z L x‖ / L) atTop (𝓝 (P x).re) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ L : ℝ in atTop, ∀ z ∈ ball (x:ℂ) r, κ.Z L z ≠ 0 := by
  have hu := disk_pos ha hx
  exact dominant hl (Complex.ofReal_ne_zero.mpr hu.ne')
    (lead_real hu (hP _ hx).1 (hP _ hx).2.2)

lemma strip
    (hl : κ.Laplace) (ha : R < a) (hP : realRoot κ a R P) (hr : r < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ r → |z.im| < δ →
      κ.Z L (a+z) ≠ 0 := by
  let Q := fun (x : ℝ × ℝ) (t : ℂ) => |t.im| < x.2 → κ.Z x.1 (a+t) ≠ 0
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ)
  have hu : ∀ᶠ x in l, ∀ t ∈ closedBall (0:ℂ) r, Q x t := by
    apply Dominance.compact_transfer (isCompact_closedBall _ _)
    intro t ht
    by_cases hd : t.im = 0
    · have he : (↑(a+t.re) : ℂ) = a+t := by
        rw [Complex.ofReal_add]
        exact congrArg ((a:ℂ) + ·) (Complex.ext rfl hd.symm)
      have hmem : (↑(a+t.re) : ℂ) ∈ ball (a:ℂ) R := by
        rw [he,mem_ball,dist_eq_norm,add_sub_cancel_left]
        exact (mem_closedBall_zero_iff.mp ht).trans_lt hr
      obtain ⟨s,hs,he'⟩ := (diameter hl ha hP hmem).2
      have hc : Continuous (fun u : ℂ => (a:ℂ) + u) := by fun_prop
      have ht' := (hc.tendsto t).eventually (isOpen_ball.eventually_mem
        (show (a:ℂ) + t ∈ ball (↑(a+t.re)) s by rw [he]; exact mem_ball_self hs))
      filter_upwards [tendsto_fst.fst.eventually he',tendsto_snd.eventually ht'] with x hx hx'
      exact fun _ => hx _ hx'
    · have hy : Tendsto (fun x : (ℝ × ℝ) × ℂ => |x.2.im|) (l ×ˢ 𝓝 t) (𝓝 |t.im|) :=
        (continuous_abs.comp Complex.continuous_im).continuousAt.tendsto.comp tendsto_snd
      filter_upwards [(tendsto_fst.snd).eventually_lt hy (abs_pos.mpr hd)] with x hx
      exact fun h => (lt_asymm h hx).elim
  obtain ⟨A,hA,B,hB,hAB⟩ := eventually_prod_iff.mp hu
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ'⟩ := (hpos.and
    (hB.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,hδ,hA.mono fun _ hx z hz => hAB hx hδ' z (mem_closedBall_zero_iff.mpr hz)⟩

lemma reflectZ (κ : Fluid) (L : ℝ) (z : ℂ) : κ.Z L (conj z) = conj (κ.Z L z) := by
  simp [Fluid.Z,gasSum,Complex.conj_tsum]

lemma reflectCentred (κ : Fluid) (a L : ℝ) (z : ℂ) :
    ‖centred (κ.Z L) a (conj z)‖ = ‖centred (κ.Z L) a z‖ := by
  have ht := reflectZ κ L ((a:ℂ)+z)
  rw [map_add,Complex.conj_ofReal] at ht
  rw [centred,centred,ht,norm_div,norm_div,Complex.norm_conj]

end
end MayerRatios.Barrier
