module

public import MayerRatios.ProfileTransform

@[expose] public section

namespace MayerRatios.Profile

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Continuation Front Shore
variable {d : ℕ} {f g v : Space d → ℝ} {z : ℂ}

lemma damp_gate (hf : Repulsive f) (hv : Gate v) (hi : Integrable v) (Y : Scene d) :
    Gate (damp f Y v) :=
  let ha : Field v := ⟨hv.meas,hv.nonneg,hi⟩
  let hb := dampField hf ha Y
  ⟨hb.meas,hb.nonneg,fun x => (damp_le hf ha Y x).trans (hv.le_one x)⟩

lemma survival (hd : 0 < d) (hf : Repulsive f) (hv : Gate v) (hi : Integrable v)
    (hz : ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35)) (he : grand f v z = 0)
    (Y : Scene d) : grand f (damp f Y v) z = 0 := by
  have ha : Field v := ⟨hv.meas,hv.nonneg,hi⟩
  obtain ⟨n,X⟩ := Y
  induction n with
  | zero =>
    rw [show damp f ⟨0,X⟩ v = v by ext x; simp [damp,avail]]
    exact he
  | succ n ih =>
    let W : Scene d := ⟨n,Fin.tail X⟩
    have he' : (⟨n+1,X⟩ : Scene d) = addPoint (X 0) W := by
      simp only [addPoint,W,Fin.cons_self_tail]
    have hd' : damp f (addPoint (X 0) W) v = blocked f (damp f W v) (X 0) := by
      ext y
      rw [blocked,damp,damp,availAdd hf,mul_assoc]
    rw [he',hd']
    exact inherited hd hf (damp_gate hf hv hi W) (dampField hf ha W).int _ hz (ih _)

lemma scale (f v : Space d → ℝ) (s : ℝ) (z : ℂ) :
    grand f (fun x => s*v x) z = grand f v (s*z) := by
  refine tsum_congr fun n => ?_
  have hc : Fields.coeff f (fun x => s*v x) n = s^n * Fields.coeff f v n := by
    unfold Fields.coeff weighted
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc,
      integral_const_mul,mul_div_assoc]
  rw [hc,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
  ring

lemma impossible (hf : Repulsive f) (hv : Field v)
    (h : ∀ Y : Scene d, grand f (damp f Y v) z = 0) : False := by
  let H := fun s : ℂ => grand f v ((1+s)*z)
  have hx (x : ℝ) (hp : 0 ≤ x) : H x = 0 := by
    let b := fun y => x * v y
    have he : v + b = fun y => (1+x) * v y := by ext y; simp [b,add_mul]
    have hL : 0 < ‖z‖ + 1 := by positivity
    have eq := Exterior.average_eq hf hv (hv.times hp) hL (show z ∈ Metric.ball 0 (‖z‖+1)
      from mem_ball_zero_iff.mpr (by linarith))
    rw [he,scale,Complex.ofReal_add,Complex.ofReal_one] at eq
    unfold H
    rw [← eq]
    simp [Exterior.average,Exterior.marked,h]
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hh : AnalyticOnNhd ℂ H Set.univ :=
    ((Exterior.grand_entire hf hv).1.comp (show Differentiable ℂ (fun s => (1+s)*z)
      by fun_prop)).differentiableOn.analyticOnNhd isOpen_univ
  have ha : ∀ᶠ x : ℝ in 𝓝[>] 0, H x = 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx'
    exact hx _ (le_of_lt hx')
  have hu := hh.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v:=0)) isPreconnected_univ (Set.mem_univ 0)
      (ht.frequently ha.frequently) (Set.mem_univ (-1))
  have hn : grand f v 0 = 1 := by
    simpa only [Complex.ofReal_zero,zero_mul,partZero hf,Complex.ofReal_one] using
      (Exterior.real_grand f v 0)
  simp [H,hn] at hu

end
end MayerRatios.Profile
