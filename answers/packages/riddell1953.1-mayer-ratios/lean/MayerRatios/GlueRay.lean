module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

namespace MayerRatios.Slit.Glue

open Filter Topology Metric
open scoped Classical ComplexConjugate
noncomputable section

variable {x y r : ℝ} {p : ℝ → ℝ} {P A B : ℂ → ℂ}

/-- The upper continuation has the prescribed real germ at this point. -/
def Fits (p : ℝ → ℝ) (P : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧ (∀ᶠ y : ℝ in 𝓝 x, A y = (p y : ℂ)) ∧
    ∀ᶠ w : ℂ in 𝓝 (x:ℂ), 0 < w.im → A w = P w

lemma real_agreement (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x)
    (he : ∀ᶠ y : ℝ in 𝓝 x, A y = B y) : A =ᶠ[𝓝 (x:ℂ)] B := by
  have ht : Tendsto Complex.ofReal (𝓝[>] x) (𝓝[≠] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun h => (ne_of_gt hy) (Complex.ofReal_injective h)
  exact (hA.frequently_eq_iff_eventually_eq hB).mp
    (ht.frequently (he.filter_mono nhdsWithin_le_nhds).frequently)

private lemma upper_point (U : Set ℂ) (hu : U ∈ 𝓝 (y:ℂ)) :
    ∃ w ∈ U, 0 < w.im := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨(y:ℂ) + ↑(δ/2) * Complex.I,hb ?_,by simpa using half_pos hδ⟩
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (half_pos hδ).le]
  exact half_lt_self hδ

private lemma cross (hP : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ P w)
    (hA : AnalyticOnNhd ℂ A (ball (x:ℂ) r))
    (hy : (y:ℂ) ∈ ball (x:ℂ) r)
    (he : ∀ᶠ w : ℂ in 𝓝 (y:ℂ), 0 < w.im → A w = P w) :
    Set.EqOn A P (ball (x:ℂ) r ∩ {w : ℂ | 0 < w.im}) := by
  have hc : Convex ℝ {w : ℂ | 0 < w.im} := convex_halfSpace_gt Complex.imLm.isLinear _
  have hi := ((convex_ball (x:ℂ) r).inter hc).isPreconnected
  have hh : ∀ᶠ w : ℂ in 𝓝 (y:ℂ), w ∈ ball (x:ℂ) r ∧
      ∀ᶠ t : ℂ in 𝓝 w, 0 < t.im → A t = P t :=
    (eventually_mem_set.mpr (isOpen_ball.mem_nhds hy)).and he.eventually_nhds
  obtain ⟨w,⟨hw,h'⟩,hw'⟩ := upper_point _ hh
  refine (hA.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (fun v hv => hP _ hv.2) hi ⟨hw,hw'⟩ ?_
  filter_upwards [h',(Complex.continuous_im.tendsto w).eventually
    (eventually_gt_nhds hw')] with v hv hv'
  exact hv hv'

private lemma transfer (hP : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ P w)
    (hA : AnalyticOnNhd ℂ A (ball (x:ℂ) r))
    {u v : ℝ} (hu : (u:ℂ) ∈ ball (x:ℂ) r) (hv : (v:ℂ) ∈ ball (x:ℂ) r)
    (heu : ∀ᶠ t : ℝ in 𝓝 u, A t = (p t : ℂ))
    (hev : ∀ᶠ t : ℝ in 𝓝 v, A t = (p t : ℂ)) :
    Fits p P u → Fits p P v := by
  rintro ⟨B,hB,hb,he⟩
  have hab := real_agreement (hA _ hu) hB (heu.and hb |>.mono fun _ ht =>
    ht.1.trans ht.2.symm)
  have he' : ∀ᶠ w : ℂ in 𝓝 (u:ℂ), 0 < w.im → A w = P w := by
    filter_upwards [hab,he] with w hw hw'
    exact fun h => hw.trans (hw' h)
  have h := cross hP hA hu he'
  refine ⟨A,hA _ hv,hev,?_⟩
  filter_upwards [isOpen_ball.mem_nhds hv] with w hw
  exact fun him => h ⟨hw,him⟩

private lemma propagate {S : Set ℝ} (hS : IsPreconnected S)
    (hg : ∀ x ∈ S, ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧
      ∀ᶠ y : ℝ in 𝓝 x, A y = (p y : ℂ))
    (hP : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ P w)
    (hx : x ∈ S) (hy : y ∈ S) : Fits p P x → Fits p P y := by
  refine hS.induction₂'
    (fun u v => Fits p P u → Fits p P v) ?_ (fun _ _ _ _ _ _ h₁ h₂ => h₂ ∘ h₁) hx hy
  intro u hu
  obtain ⟨A,hA,he⟩ := hg u hu
  obtain ⟨δ,hδ,ha⟩ := eventually_nhds_iff_ball.mp hA.eventually_analyticAt
  have hU := mem_ball_self (x := (u:ℂ)) hδ
  have hV := (Complex.continuous_ofReal.tendsto u).eventually
    (eventually_mem_set.mpr (ball_mem_nhds _ hδ))
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [he.eventually_nhds,hV] with v hev hv
  exact ⟨transfer hP ha hU hv he hev, transfer hP ha hv hU hev he⟩

lemma along {S : Set ℝ} (hS : IsPreconnected S) (hs : S ∈ 𝓝[>] (0:ℝ))
    (hg : ∀ x ∈ S, ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧
      ∀ᶠ y : ℝ in 𝓝 x, A y = (p y : ℂ))
    (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ P {z | 0 < z.im ∨ ‖z‖ < r})
    (he : ∀ᶠ x : ℝ in 𝓝[>] 0, P x = (p x : ℂ)) :
    ∀ x ∈ S, Fits p P x := by
  have h₀ := (eventually_nhdsWithin_iff.mp he).eventually_nhds
  have h₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hs' : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ S := hs
  obtain ⟨x,hsx,hx,hxr,hx'⟩ := (hs'.and (h₁.and
    (((eventually_lt_nhds hr).and h₀).filter_mono nhdsWithin_le_nhds))).exists
  have hfit : Fits p P x := by
    refine ⟨P,ha _ (.inr (by simpa [abs_of_pos hx] using hxr)),?_,
      Eventually.of_forall fun _ _ => rfl⟩
    filter_upwards [hx',eventually_gt_nhds hx] with y hy hy'
    exact hy hy'
  exact fun _ hy => propagate hS hg (fun _ h => ha _ (.inl h)) hsx hy hfit

def reflect (P : ℂ → ℂ) : ℂ → ℂ := conj ∘ P ∘ conj

private lemma reflected {z : ℂ} (ha : AnalyticAt ℂ P (conj z)) :
    AnalyticAt ℂ (reflect P) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at ha ⊢
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually ha] with w hw
  exact differentiableAt_conj_conj_iff.mpr hw

/-- Reflection of the upper germ with its prescribed real boundary values. -/
def extend (p : ℝ → ℝ) (P : ℂ → ℂ) (z : ℂ) :=
  if 0 < z.im then P z else if z.im < 0 then reflect P z else (p z.re : ℂ)

private lemma analytic_real (hfit : Fits p P x) :
    AnalyticAt ℂ (extend p P) x := by
  obtain ⟨A,hA,he,hP⟩ := hfit
  have hA' : AnalyticAt ℂ (reflect A) x := reflected (by simpa using hA)
  have hr : A =ᶠ[𝓝 (x:ℂ)] reflect A := by
    apply real_agreement hA hA'
    filter_upwards [he] with y hy
    simp [reflect,hy]
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (x:ℂ)) (𝓝 (x:ℂ)) := by
    simpa using Complex.continuous_conj.tendsto (x:ℂ)
  apply hA.congr
  filter_upwards [hP,hr,ht.eventually hP,(Complex.continuous_re.tendsto (x:ℂ)).eventually he]
    with z hz hz' hz'' hz₀
  unfold extend
  split_ifs with hp hn
  · exact hz hp
  · rw [hz']
    have hc := hz'' (by simpa using hn)
    simp only [reflect,Function.comp_apply,hc]
  have hze : z.im = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
  have hreal : z = (z.re:ℂ) := Complex.ext rfl hze
  exact (congrArg A hreal).trans hz₀

lemma analytic {S : Set ℝ} (hP : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ P w)
    (hr : ∀ x ∈ S, Fits p P x) :
    AnalyticOnNhd ℂ (extend p P) {z | 0 < z.im ∨ z.re ∈ S} := by
  intro z hz
  rcases lt_trichotomy 0 z.im with hp|he|hn
  · apply (hP _ hp).congr
    filter_upwards [(Complex.continuous_im.tendsto z).eventually (eventually_gt_nhds hp)]
      with t ht
    simp [extend,ht]
  · have hreal : z = (z.re:ℂ) := Complex.ext rfl he.symm
    exact hreal.symm ▸ analytic_real (hr z.re (hz.resolve_left he.not_lt))
  apply (reflected (P := P) (z := z) (hP _ (by simpa using hn))).congr
  filter_upwards [(Complex.continuous_im.tendsto z).eventually (eventually_lt_nhds hn)]
    with t ht
  simp [extend,ht,ht.not_gt]

end
end MayerRatios.Slit.Glue

namespace MayerRatios.Slit

open Filter Topology Glue

/-- Continue through a real interval carrying analytic germs. -/
theorem glueThrough {p : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S) (hs : S ∈ 𝓝[>] (0:ℝ))
    (hg : ∀ x ∈ S, ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧
      ∀ᶠ y : ℝ in 𝓝 x, A y = (p y : ℂ))
    {r : ℝ} (hr : 0 < r) {P : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ P {z | 0 < z.im ∨ ‖z‖ < r})
    (he : ∀ᶠ x : ℝ in 𝓝[>] 0, P x = (p x : ℂ)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ z.re ∈ S} ∧
      ∀ x ∈ S, F x = (p x : ℂ) := by
  exact ⟨extend p P,analytic (fun _ h => ha _ (.inl h)) (along hS hs hg hr ha he),
    fun _ _ => by simp [extend]⟩

/-- An upper continuation of a germ analytic along the positive axis extends to the right. -/
theorem glueRay {p : ℝ → ℝ}
    (hg : ∀ x : ℝ, 0 < x → ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧
      ∀ᶠ y : ℝ in 𝓝 x, A y = (p y : ℂ))
    {r : ℝ} (hr : 0 < r) {P : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ P {z | 0 < z.im ∨ ‖z‖ < r})
    (he : ∀ᶠ x : ℝ in 𝓝[>] 0, P x = (p x : ℂ)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ 0 < z.re} ∧
      ∀ x : ℝ, 0 < x → F x = (p x : ℂ) := by
  exact glueThrough isPreconnected_Ioi self_mem_nhdsWithin hg hr ha he

end MayerRatios.Slit
