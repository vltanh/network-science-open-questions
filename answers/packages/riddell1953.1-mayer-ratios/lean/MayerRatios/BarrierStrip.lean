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

variable {h p r a R : ℝ} {P : ℂ → ℂ}

def realRoot (h p a R : ℝ) (P : ℂ → ℂ) :=
  ∀ x : ℝ, (x:ℂ) ∈ ball (a:ℂ) R →
    (P x).im = 0 ∧ 0 < (P x).re ∧ H h p x (P x) = 0

lemma disk_pos (ha : R < a) {x : ℝ} (hx : (x:ℂ) ∈ ball (a:ℂ) R) : 0 < x := by
  rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hx
  linarith only [ha,(abs_lt.mp hx).1]

lemma diameter (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : Laplace h p) (ha : R < a) (hP : realRoot h p a R P)
    {x : ℝ} (hx : (x:ℂ) ∈ ball (a:ℂ) R) :
    Tendsto (fun L : ℝ => Real.log ‖Z h p L x‖ / L) atTop (𝓝 (P x).re) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ L : ℝ in atTop, ∀ z ∈ ball (x:ℂ) r, Z h p L z ≠ 0 := by
  have hu := disk_pos ha hx
  exact dominant hh hw hp hp' hl (Complex.ofReal_ne_zero.mpr hu.ne')
    (lead_real hh hp hp' hu (hP _ hx).1 (hP _ hx).2.2)

lemma strip (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : Laplace h p) (ha : R < a) (hP : realRoot h p a R P) (hr : r < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ r → |z.im| < δ →
      Z h p L (a+z) ≠ 0 := by
  let Q := fun (x : ℝ × ℝ) (t : ℂ) => |t.im| < x.2 → Z h p x.1 (a+t) ≠ 0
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
      obtain ⟨s,hs,he'⟩ := (diameter hh hw hp hp' hl ha hP hmem).2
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

lemma reflectZ (h p L : ℝ) (z : ℂ) : Z h p L (conj z) = conj (Z h p L z) := by
  simp [Z,gasSum,Complex.conj_tsum]

lemma reflectCentred (h p a L : ℝ) (z : ℂ) :
    ‖centred (Z h p L) a (conj z)‖ = ‖centred (Z h p L) a z‖ := by
  have ht := reflectZ h p L ((a:ℂ)+z)
  rw [map_add,Complex.conj_ofReal] at ht
  rw [centred,centred,ht,norm_div,norm_div,Complex.norm_conj]

end
end MayerRatios.Barrier
