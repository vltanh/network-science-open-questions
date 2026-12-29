module

public import EdgeOrders.LogLimit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

open Filter Topology

namespace Window

variable {ι : Type} {l : Filter ι}

/-- A family of typical even degree vectors along a square-root regime. -/
structure Path (l : Filter ι) where
  n : ι → ℕ
  d : ι → ℕ
  m : ι → ℕ
  j : ∀ i, Fin (n i) → ℕ
  c : ℝ
  θ : ℝ
  z : ℝ
  K : ℝ
  hc : 0 < c
  hθ : 0 < θ
  hz : 0 < z
  hK : 0 < K
  hn : Tendsto n l atTop
  hd : ∀ᶠ i in l, 1 ≤ d i ∧ n i*d i = 2*m i
  hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) l (𝓝 c)
  typical : ∀ᶠ i in l, Even (∑ v, j i v) ∧ profileEnergy (d i) θ z (j i) ≤ K*d i

namespace Path

variable (P : Path l)

def N (i : ι) : ℝ := P.n i
def D (i : ι) : ℝ := P.d i
def E (i : ι) : ℝ := P.m i
def q (i : ι) : ℕ := profileSize (P.j i)
def Q (i : ι) : ℝ := P.q i
def H (i : ι) : ℝ := 2*P.Q i/P.D i
def S (i : ι) : ℝ := moment (P.j i) 2/P.D i
def M (i : ι) : ℝ := margin (P.j i)/P.D i
def x (i : ι) : ℝ := P.D i/P.N i

theorem N_top : Tendsto P.N l atTop := tendsto_natCast_atTop_atTop.comp P.hn

theorem D_top : Tendsto P.D l atTop := by
  have h := P.hx.pos_mul_atTop P.hc (Real.tendsto_sqrt_atTop.comp P.N_top)
  refine h.congr' ?_
  filter_upwards [P.N_top.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hi).ne'

theorem shape : ∀ᶠ i in l, 0 < P.D i ∧ 0 < P.N i ∧ 0 < P.E i ∧ P.N i*P.D i=2*P.E i := by
  filter_upwards [P.N_top.eventually (eventually_gt_atTop 0),P.hd] with i hn hd
  have hd' : 0 < P.D i := Nat.cast_pos.mpr hd.1
  have he : P.N i*P.D i=2*P.E i := by unfold N D E; exact_mod_cast hd.2
  exact ⟨hd',hn,by nlinarith,he⟩

theorem E_top : Tendsto P.E l atTop := by
  have h := (P.N_top.atTop_mul_atTop₀ P.D_top).atTop_mul_pos
    (show (0:ℝ)<1/2 by norm_num) tendsto_const_nhds
  refine h.congr' ?_
  filter_upwards [P.shape] with i hi
  linarith only [hi.2.2.2]

theorem ratio_limit : Tendsto (fun i => P.D i^2/P.N i) l (𝓝 (P.c^2)) := by
  refine (P.hx.pow 2).congr' ?_
  filter_upwards [P.shape] with i hi
  change (P.D i/Real.sqrt (P.N i))^2 = _
  rw [div_pow, Real.sq_sqrt hi.2.1.le]

theorem x_limit : LogLimit l P.D P.x 0 := by
  apply LogLimit.of_scaled P.D_top
  have h := P.ratio_limit.mul (log_small P.D_top)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [P.shape] with i hi
  have hd := hi.1
  unfold x
  simp only [sub_zero]
  field_simp

theorem size_limit : Tendsto (fun i => P.D i^3/P.E i) l (𝓝 (2*P.c^2)) := by
  refine (P.ratio_limit.const_mul 2).congr' ?_
  filter_upwards [P.shape] with i hi
  obtain ⟨hd,hn,hm,he⟩ := hi
  field_simp
  nlinarith [congrArg (fun x => x*P.D i^2) he]

theorem moments : ∀ᶠ i in l,
    (2*P.Q i-P.D i*P.θ)^2 ≤ P.K*P.D i ∧
    (moment (P.j i) 2-P.D i*P.z)^2 ≤ P.K*P.D i ∧
    moment (P.j i) 3 ≤ P.K*P.D i := by
  filter_upwards [P.typical] with i h
  have hh : (∑ v, (P.j i v:ℝ)) = 2*P.Q i := by
    rw [← Nat.cast_sum]
    unfold Q q profileSize
    exact_mod_cast (Nat.two_mul_div_two_of_even h.1).symm
  have hu : 0 ≤ moment (P.j i) 3 := sum_nonneg fun _ _ => by positivity
  have he := h.2
  rw [profileEnergy,hh] at he
  change (2*P.Q i-P.D i*P.θ)^2 + (moment (P.j i) 2-P.D i*P.z)^2 +
    moment (P.j i) 3 ≤ P.K * P.D i at he
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [he,hu,sq_nonneg (2*P.Q i-P.D i*P.θ),
      sq_nonneg (moment (P.j i) 2-P.D i*P.z)]

private theorem concentration {f : ι → ℝ} {b : ℝ}
    (h : ∀ᶠ i in l, (f i-P.D i*b)^2 ≤ P.K*P.D i) :
    LogLimit l P.D (fun i => f i/P.D i) b := by
  refine LogLimit.of_power P.D_top 2 P.K ?_
  filter_upwards [P.shape,h] with i hi hh
  have hd := hi.1
  rw [sq_abs]
  field_simp
  linarith

theorem H_limit : LogLimit l P.D P.H P.θ :=
  P.concentration (f := fun i => 2*P.Q i) (P.moments.mono fun _ h => h.1)

theorem S_limit : LogLimit l P.D P.S P.z :=
  P.concentration (f := fun i => moment (P.j i) 2) (P.moments.mono fun _ h => h.2.1)

theorem M_limit : LogLimit l P.D P.M P.θ := by
  let a (i : ι) : ℝ := (univ.sup (P.j i):ℕ)
  have h : ∀ᶠ i in l, a i^3 ≤ P.K*P.D i := by
    filter_upwards [P.moments] with i hi
    refine le_trans ?_ hi.2.2
    rcases (univ : Finset (Fin (P.n i))).eq_empty_or_nonempty with he|hne
    · rw [moment,he,sum_empty]
      simp [a,he]
    obtain ⟨v,hv,hv'⟩ := exists_mem_eq_sup _ hne (P.j i)
    unfold a
    rw [hv']
    exact single_le_sum (f := fun w => (P.j i w:ℝ)^3) (fun _ _ => by positivity) hv
  have hc : LogLimit l P.D (fun i => 2*a i*(a i+1)/P.D i) 0 := by
    refine LogLimit.of_power P.D_top 3 (64*P.K^2) ?_
    filter_upwards [P.shape,h] with i hi hk
    have hd := hi.1
    have ha : 0 ≤ a i := by unfold a; positivity
    have ha' : a i ≤ a i^2 := by
      let b := univ.sup (P.j i)
      have hh : b ≤ b^2 := Nat.le_self_pow (by norm_num) b
      change (b:ℝ) ≤ (b:ℝ)^2
      exact_mod_cast hh
    have h1 : 2*a i*(a i+1) ≤ 4*a i^2 := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 3
    have h3 := pow_le_pow_left₀ (by positivity) hk 2
    rw [sub_zero,abs_of_nonneg (by positivity)]
    field_simp
    linarith only [h2,h3]
  have ht := P.H_limit.sub hc
  rw [sub_zero] at ht
  exact ht.congr (Eventually.of_forall fun i => by
    simp only [M,H,margin,Q,q,a,sub_div])

theorem Q_ratio : Tendsto (fun i => P.Q i/P.D i) l (𝓝 (P.θ/2)) := by
  refine (P.H_limit.limit.div_const 2).congr' (Eventually.of_forall fun i => ?_)
  unfold H
  ring

theorem Q_top : Tendsto P.Q l atTop := by
  refine (P.Q_ratio.pos_mul_atTop (half_pos P.hθ) P.D_top).congr' ?_
  filter_upwards [P.shape] with i h
  exact div_mul_cancel₀ _ h.1.ne'

theorem Q_small : Tendsto (fun i => P.Q i/P.E i) l (𝓝 0) := by
  have h := P.Q_ratio.mul ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop P.N_top)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [P.shape] with i hi
  obtain ⟨hd,hn,hm,he⟩ := hi
  field_simp
  nlinarith [congrArg (fun x => P.Q i*x) he]

theorem log_steps : Tendsto (fun i => Real.log (P.E i)/P.D i) l (𝓝 0) := by
  have hc := P.hc
  have h := ((log_small P.D_top).const_mul 3).sub
    ((P.size_limit.log (by positivity)).div_atTop P.D_top)
  rw [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [P.shape] with i hi
  obtain ⟨hd,_,hm,_⟩ := hi
  simp only [Real.log_div (by positivity : P.D i^3 ≠ 0) hm.ne',Real.log_pow]
  push_cast
  ring

theorem regular_ratio :
    Tendsto (fun i => P.D i^2/(P.N i-1)) l (𝓝 (P.c^2)) := by
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub P.N_top.inv_tendsto_atTop
  rw [sub_zero] at hh
  have h := P.ratio_limit.div hh one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [P.shape] with i hi
  have hn := hi.2.1
  simp only [Pi.div_apply,Pi.inv_apply,← one_div (P.N i),one_sub_div hn.ne',
    div_div_div_cancel_right₀ hn.ne']

theorem density_limit :
    Tendsto (fun i => P.D i/(P.N i-1)) l (𝓝 0) := by
  refine (P.regular_ratio.div_atTop P.D_top).congr' ?_
  filter_upwards [P.shape] with i hi
  have hd := hi.1
  field_simp

theorem sizes : ∀ᶠ i in l, ∀ D, localized D (P.j i) → profileOk (P.m i) D (P.j i) := by
  filter_upwards [P.typical,P.shape,P.Q_top.eventually (eventually_ge_atTop 4),
    P.Q_small.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    P.M_limit.limit.eventually_const_lt P.hθ] with i hi hs hq hr hm
  intro D hd
  have hq' : 4 ≤ P.q i := by unfold Q at hq; exact_mod_cast hq
  have ht : 2*P.q i ≤ P.m i := by
    rw [div_lt_iff₀ hs.2.2.1] at hr
    have hh : 2*P.Q i ≤ P.E i := by linarith
    unfold Q E at hh
    exact_mod_cast hh
  refine ⟨hd,(Nat.two_mul_div_two_of_even hi.1).symm,
    show 1 ≤ P.q i by omega,ht,show P.q i+4 ≤ P.m i by omega,?_⟩
  exact (div_pos_iff_of_pos_right hs.1).mp hm

end Path

end Window

end EdgeOrders
