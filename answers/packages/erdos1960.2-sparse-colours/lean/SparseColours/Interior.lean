module

public import SparseColours.CentralSpan

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {n R Γ q r m : ℕ} [NeZero q] {C μ c δ u : ℝ}
open Real (sqrt exp)
variable {P : ℕ → ℝ}

open Filter Topology

lemma near_quantile (hv : CrossLaw μ C n (failureProb (Fin n) q r))
    (hC : 0 < C) (hu : 0 < u) (hu' : u < 1) (hn : 1 ≤ n)
    {A : ℝ} (h : LocalBound n μ c A δ (failureProb (Fin n) q r))
    (hs : (centralSize C u + 1) * sqrt n ≤ δ*n) :
    let k := crossingQuantile (Fin n) q r u
    |(k:ℝ)-μ| ≤ (centralSize C u + 1) * sqrt n ∧
    |failureProb (Fin n) q r k - u| ≤ A / sqrt n := by
  intro k
  have hk : 0 < k := crossing_pos _ _ _ hu hu'.le
  have hl := crossing_cdf (Fin n) q r hu'.le
  have hr := before_crossing (V:=Fin n) (q:=q) (r:=r) (a:=u) (Nat.sub_lt hk (by decide : 0 < 1))
  have hw := quantile_position hv hC hu hu' hn hk hl hr
  refine ⟨hw.1,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  have hh := (h.step _ (hw.2.trans hs)).2
  rw [Nat.sub_add_cancel hk] at hh
  exact (sub_le_sub_left hr.le _).trans hh

lemma tendsto_abs_diff {f : ℕ → ℝ} {v : ℝ} :
    Tendsto f atTop (𝓝 v) ↔ Tendsto (fun n => |f n - v|) atTop (𝓝 0) := by
  simpa only [Real.dist_eq] using (tendsto_iff_dist_tendsto_zero (f:=f) (a:=v) (x:=atTop))

theorem critical_interior (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ)
    {m r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, r n ≤ R*n) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => failureProb (Fin n) q (r n) (m n)) atTop (𝓝 u) ↔
      Tendsto (fun n => ((m n:ℝ) - crossingQuantile (Fin n) q (r n) u) /
        Real.sqrt n) atTop (𝓝 0) := by
  obtain ⟨c,C,δ,hc,hC,hδ,hh⟩ := local_controls hq R
  obtain ⟨B,hB,hv⟩ := law_uniform hq R
  let k := fun n => crossingQuantile (Fin n) q (r n) u
  let p := fun n => failureProb (Fin n) q (r n)
  let y := fun n => meanAt q n (r n)
  let z := fun n => ((m n:ℝ)-k n) / sqrt n
  let D := centralSize B u + 2
  have hz : ∀ᶠ n : ℕ in atTop, |(k n:ℝ)-y n| ≤ (centralSize B u+1)*sqrt n ∧
      |p n (k n)-u| ≤ C / sqrt n := by
    filter_upwards [hh,hv,hr,root_scale (centralSize B u+1) hδ,eventually_ge_atTop 1]
      with n hn h h' hs hn'
    exact near_quantile (h _ h') hB hu hu' hn' (hn _ h') hs
  have hp : Tendsto (fun n => p n (k n)) atTop (𝓝 u) := by
    refine tendsto_abs_diff.mpr (Tendsto.squeeze' tendsto_const_nhds ?_
      (.of_forall fun _ => abs_nonneg _) (hz.mono fun _ h => h.2))
    exact (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop C
  let a := c * exp (-C*D^2)
  have h₀ : 0 < a := by unfold a; positivity
  have hg : ∀ᶠ n in atTop, |(m n:ℝ)-y n| ≤ D * sqrt n →
      a * |z n| ≤ |p n (m n) - p n (k n)| ∧ |p n (m n) - p n (k n)| ≤ C * |z n| := by
    filter_upwards [hh,hr,hz,root_scale D hδ,eventually_ge_atTop 1] with n hn h he hs hn'
    intro hm
    exact (hn _ h).slope hn' hs (he.1.trans (mul_le_mul_of_nonneg_right
      (by unfold D; linarith) (Real.sqrt_nonneg _))) hm
  constructor
  · intro hm
    have he := (hm.sub hp).abs
    rw [sub_self,abs_zero] at he
    have hw := he.div_const a
    rw [zero_div] at hw
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr (Tendsto.squeeze' tendsto_const_nhds hw
      (.of_forall fun _ => abs_nonneg _) ?_)
    have h₁ : halfGap u < u := by unfold halfGap; linarith only [hu,min_le_left u (1-u)]
    have h₂ : u < 1-halfGap u := by unfold halfGap; linarith only [hu',min_le_right u (1-u)]
    filter_upwards [hg,hv,hr,hm.eventually_const_lt h₁,hm.eventually_lt_const h₂] with n h hv' hr' hl hh'
    have hj := central_position (hv' _ hr') hB hu hu' hl.le (by linarith only [hh'])
    apply (le_div_iff₀ h₀).mpr
    rw [mul_comm]
    exact (h (hj.trans (mul_le_mul_of_nonneg_right (by unfold D; linarith)
      (Real.sqrt_nonneg _)))).1
  · intro hm
    have ht := hm.abs
    rw [abs_zero] at ht
    have he : Tendsto (fun n => p n (m n) - p n (k n)) atTop (𝓝 0) := by
      have hh' := ht.const_mul C
      rw [mul_zero] at hh'
      refine (tendsto_zero_iff_abs_tendsto_zero _).mpr (Tendsto.squeeze' tendsto_const_nhds hh'
        (.of_forall fun _ => abs_nonneg _) ?_)
      filter_upwards [hg,hz,ht.eventually_lt_const zero_lt_one,eventually_ge_atTop 1] with n h hy hh' hn
      rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_lt_iff₀ (by positivity),one_mul] at hh'
      apply (h _).2
      refine (abs_sub_le _ (k n:ℝ) _).trans ?_
      unfold D
      change |(m n:ℝ)-k n| < _ at hh'
      linarith only [hy.1,hh']
    simpa [p] using he.add hp

end SparseColours.Occ
