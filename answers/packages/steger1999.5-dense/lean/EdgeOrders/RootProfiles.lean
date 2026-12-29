module

public import EdgeOrders.ProfileLoss

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

open Filter Topology

namespace Window

variable {ι : Type} {l : Filter ι}

theorem slope_identity (n d m q : ℕ) (hd : 0 < (d:ℝ)) (hn : 0 < (n:ℝ))
    (hm : 0 < (m:ℝ)) (hq : 0 < (q:ℝ)) (he : (n:ℝ)*d = 2*m) (z : ℝ) :
    cliqueRate m q - 2*q*Real.log z =
      d * terminalSlope (d/Real.sqrt n) (2*(q:ℝ)/d) z := by
  have h := congrArg Real.log he
  rw [Real.log_mul hn.ne' hd.ne',Real.log_mul (by norm_num) hm.ne'] at h
  rw [cliqueRate,terminalSlope,Real.log_div hd.ne' (by positivity),Real.log_sqrt hn.le,
    Real.log_div (by positivity) hd.ne',Real.log_mul (by norm_num) hq.ne']
  field_simp
  linarith only [h]

theorem terminal_tangent (c θ z : ℝ) (hc : 0 < c) (hθ : 0 < θ) (hz : 0 < z) :
    -3/2*windowMin c z ≤ terminalSlope c θ z := by
  have hw : 0 < windowMin c z := Real.exp_pos _
  have h := Real.log_le_sub_one_of_pos (div_pos hw hθ)
  rw [Real.log_div hw.ne' hθ.ne',le_sub_iff_add_le,le_div_iff₀ hθ] at h
  have hh : Real.log (windowMin c z) = (2/3)*(Real.log z-Real.log 2-Real.log c) := by
    rw [windowMin,Real.log_exp,Real.log_div hz.ne' (by positivity),
      Real.log_mul (by norm_num) hc.ne']
    ring
  rw [hh] at h
  unfold terminalSlope
  linarith

namespace Path

variable (P : Path l)

theorem slope_limit : Tendsto (fun i => terminalSlope (P.D i/Real.sqrt (P.N i)) (P.H i) P.z) l
    (𝓝 (terminalSlope P.c P.θ P.z)) := by
  have h₁ := (P.hx.log P.hc.ne').const_mul 2
  have h₂ := (P.H_limit.limit.log P.hθ.ne').const_mul 3
  exact (P.H_limit.limit.div_const 2).mul (((((h₁.add h₂).add_const
    (2*Real.log 2)).sub_const 3).sub_const (2*Real.log P.z)))

theorem lower : ∀ ε > (0:ℝ), ∀ᶠ i in l,
    (∀ D, localized D (P.j i) → profileOk (P.m i) D (P.j i)) ∧
    -3*P.D i/2 * windowMin (P.D i/Real.sqrt (P.N i)) P.z -
      P.z^2/(4*P.θ^2)*Real.log (P.D i) - P.allowance ≤
        profileRate (P.n i) (P.d i) (P.m i) (P.j i) - 2*P.Q i*Real.log P.z ∧
    P.D i*(terminalSlope P.c P.θ P.z - ε) ≤
      profileRate (P.n i) (P.d i) (P.m i) (P.j i) - 2*P.Q i*Real.log P.z := by
  intro ε hε
  have h := (P.slope_limit.sub
    ((log_small P.D_top).const_mul (P.z^2/(4*P.θ^2)))).sub
      ((tendsto_const_nhds (x:=P.allowance)).div_atTop P.D_top)
  rw [mul_zero,sub_zero,sub_zero] at h
  filter_upwards [P.total_loss,P.sizes,P.shape,P.Q_top.eventually (eventually_gt_atTop 0),
    h.eventually_const_lt (sub_lt_self _ hε)] with i ht hs hi hq hu
  obtain ⟨hd,hn,hm,he⟩ := hi
  have h₀ : cliqueRate (P.m i) (P.q i) - 2*P.Q i*Real.log P.z =
      P.D i * terminalSlope (P.D i/Real.sqrt (P.N i)) (P.H i) P.z :=
    slope_identity _ _ _ _ hd hn hm hq he _
  refine ⟨hs,?_,?_⟩
  · have hp : 0 < P.H i := by unfold H; positivity
    have h₁ := terminal_tangent (P.D i/Real.sqrt (P.N i)) (P.H i) P.z (by positivity) hp P.hz
    linarith only [ht,h₀,mul_le_mul_of_nonneg_left h₁ hd.le]
  have hh := mul_le_mul_of_nonneg_left hu.le hd.le
  simp only [mul_sub,←mul_div_assoc, mul_div_cancel_left₀ _ hd.ne'] at hh
  linarith only [hh,h₀,ht]

end Path

end Window

open Filter Topology

/-- A uniform logarithmic lower bound and limiting slope for typical even degree profiles. -/
theorem rootProfiles (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (K θ z : ℝ) (hK : 0 < K) (hθ : 0 < θ) (hz : 0 < z) :
    ∃ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ j : Fin (n i) → ℕ,
      Even (∑ v, j v) → profileEnergy (d i) θ z j ≤ K*d i →
      (∀ D, localized D j → profileOk (m i) D j) ∧
      -3*(d i:ℝ)/2 * windowMin ((d i:ℝ)/Real.sqrt (n i)) z -
        z^2/(4*θ^2)*Real.log (d i) - B ≤ profileRate (n i) (d i) (m i) j -
        2*profileSize j*Real.log z ∧
      d i*(terminalSlope c θ z - ε) ≤ profileRate (n i) (d i) (m i) j -
        2*profileSize j*Real.log z := by
  let Ω := Σ i, Fin (n i) → ℕ
  let F : Ω → ℕ := Sigma.fst
  let S : Set Ω := {p | Even (∑ v, p.2 v) ∧ profileEnergy (d p.1) θ z p.2 ≤ K*d p.1}
  let l : Filter Ω := comap F atTop ⊓ principal S
  have hF : Tendsto F l atTop := tendsto_comap.mono_left inf_le_left
  let P : Window.Path l := {
    n := n ∘ F
    d := d ∘ F
    m := m ∘ F
    j := Sigma.snd
    c := c
    θ := θ
    z := z
    K := K
    hc := hc
    hθ := hθ
    hz := hz
    hK := hK
    hn := hn.comp hF
    hd := hF.eventually hd
    hx := hx.comp hF
    typical := eventually_inf_principal.mpr (Eventually.of_forall fun _ hi => hi) }
  refine ⟨P.allowance,fun ε hε => ?_⟩
  have ht := eventually_comap.mp (eventually_inf_principal.mp (P.lower ε hε))
  filter_upwards [ht] with i hi
  exact fun j hj hu => hi ⟨i,j⟩ rfl ⟨hj,hu⟩

end EdgeOrders
