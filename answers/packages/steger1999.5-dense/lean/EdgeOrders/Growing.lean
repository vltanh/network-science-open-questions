module

public import EdgeOrders.ConstantCost
public import EdgeOrders.LogLimit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

open Filter Topology

namespace Growing

/-- Degree scale for regular terminal graphs. -/
structure Scale where
  n : ℕ → ℕ
  d : ℕ → ℕ
  m : ℕ → ℕ
  α : ℝ
  ha : 0 < α
  hn : Tendsto n atTop atTop
  hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i
  hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop

namespace Scale

variable (P : Scale)

def N (i : ℕ) : ℝ := P.n i
def D (i : ℕ) : ℝ := P.d i
def x (i : ℕ) : ℝ := P.D i/P.N i
def u (i : ℕ) : ℝ := P.D i^2/P.N i
def k (i : ℕ) : ℕ := 2*⌊P.α*P.u i/2⌋₊
def q (i : ℕ) : ℕ := P.d i * ⌊P.α*P.u i/2⌋₊
def K (i : ℕ) : ℝ := P.k i
def r (i : ℕ) : ℝ := P.K i/P.u i
def y (i : ℕ) : ℝ := P.K i/P.D i
def lower (i : ℕ) : ℝ := 1+Real.log 4-Real.log (P.r i)-sizeCost (P.D i) (P.K i)

theorem shape : ∀ᶠ i in atTop,
    0 < P.N i ∧ 0 < P.D i ∧ 0 < P.u i ∧ P.x i ≤ 1/2 ∧ P.n i ≤ P.d i^2 := by
  filter_upwards [P.hd, P.hn.eventually (eventually_ge_atTop 1),
    P.hp.eventually (eventually_ge_atTop 1)] with i h hn hp
  have hn' : 0 < P.N i := Nat.cast_pos.mpr hn
  have hd : 0 < P.D i := Nat.cast_pos.mpr h.1
  have hh : 2*P.D i ≤ P.N i := by unfold D N; exact_mod_cast h.2.1
  have ht : P.N i ≤ P.D i^2 := (one_le_div hn').mp hp
  refine ⟨hn',hd,by unfold u; positivity,(div_le_iff₀ hn').mpr (by linarith),?_⟩
  unfold N D at ht
  exact_mod_cast ht

theorem D_top : Tendsto P.D atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ P.hp
  filter_upwards [P.shape] with i h
  change P.u i ≤ _
  rw [u,div_le_iff₀ h.1]
  have h₁ := (div_le_iff₀ h.1).mp h.2.2.2.1
  nlinarith [h.2.1]

theorem u_top : Tendsto P.u atTop atTop := P.hp

theorem r_limit : Tendsto P.r atTop (𝓝 P.α) := by
  have h := (tendsto_const_nhds (x:=P.α)).sub
    ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop P.u_top)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [P.shape] with i hi
    have hu := hi.2.2.1
    have hb := Nat.lt_floor_add_one (P.α*P.u i/2)
    change P.α - 2/P.u i ≤ P.K i/P.u i
    rw [le_div_iff₀ hu,sub_mul,div_mul_cancel₀ _ hu.ne']
    unfold K k
    push_cast
    linarith
  filter_upwards [P.shape] with i hi
  have hu := hi.2.2.1
  have ha := P.ha
  have hb := Nat.floor_le (show 0 ≤ P.α*P.u i/2 by positivity)
  rw [r,div_le_iff₀ hu]
  unfold K k
  push_cast
  linarith

theorem K_top : Tendsto P.K atTop atTop := by
  refine (P.r_limit.pos_mul_atTop P.ha P.u_top).congr' ?_
  filter_upwards [P.shape] with i hi
  exact div_mul_cancel₀ _ hi.2.2.1.ne'

theorem lower_limit : Tendsto P.lower atTop (𝓝 (1+Real.log 4 - Real.log P.α)) := by
  have h₁ := (tendsto_const_nhds (x:=(4000:ℝ))).div_atTop P.K_top
  have h₂ := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop P.D_top
  have h₃ := (((tendsto_const_nhds (x:=(1:ℝ))).div_atTop P.K_top).add
    (Window.log_small P.K_top)).const_mul 4
  have h := ((tendsto_const_nhds (x:=1 + Real.log 4)).sub
    (P.r_limit.log P.ha.ne')).sub ((h₁.add h₂).add h₃)
  simp only [add_zero,mul_zero,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  unfold lower sizeCost
  ring

theorem y_ratio : ∀ᶠ i in atTop, P.y i = P.r i * P.x i := by
  filter_upwards [P.shape] with i h
  have hn := h.1
  have hd := h.2.1
  unfold y r x u
  field_simp

theorem density_limit (hx : Tendsto P.x atTop (𝓝 0)) :
    Tendsto (fun i => densityCost (P.x i) (P.y i)) atTop (𝓝 0) := by
  have hy := (P.r_limit.mul hx).congr' (show (fun i => P.r i * P.x i) =ᶠ[atTop] P.y from P.y_ratio.mono fun _ h => h.symm)
  rw [mul_zero] at hy
  have h := ((((hx.const_mul 4).mul hy).add (hx.const_mul 51)).add (hy.const_mul 2)).add
    (((hy.const_mul 2).sqrt).const_mul 10)
  simp only [mul_zero,add_zero,Real.sqrt_zero] at h
  exact h

theorem eighth (ha : P.α < 1/4) : ∀ᶠ i in atTop, P.y i ≤ 1/8 := by
  filter_upwards [P.shape,P.r_limit.eventually_lt_const ha,P.y_ratio] with i hi hr hy
  have hx : 0 ≤ P.x i := div_nonneg hi.2.1.le hi.1.le
  rw [hy]
  exact (mul_le_mul_of_nonneg_right hr.le hx).trans (by linarith [hi.2.2.2.1])

theorem realize (b : ℝ) (hy : ∀ᶠ i in atTop, P.y i ≤ 1/8)
    (hb : ∀ᶠ i in atTop, b ≤ P.r i/2*(P.lower i - densityCost (P.x i) (P.y i))) :
    ∀ᶠ i in atTop, ∃ q k : ℕ, 1 ≤ k ∧ 8*k ≤ P.d i ∧ P.d i*k = 2*q ∧
      b * ((P.d i:ℝ)^3/P.n i) ≤ constantRate (P.n i) (P.d i) (P.m i) q k := by
  filter_upwards [P.shape,P.hd,hy,hb,P.K_top.eventually (eventually_ge_atTop 1)] with
    i hi hh hy' h h1
  have hn := hi.1
  have hd := hi.2.1
  have hk : 1 ≤ P.k i := Nat.one_le_cast.mp h1
  have hk' : 8*P.k i ≤ P.d i := by
    have hu := (div_le_iff₀ hd).mp hy'
    have ht : 8*P.K i ≤ P.D i := by linarith
    unfold D K at ht
    exact_mod_cast ht
  have hs : P.d i*P.k i = 2*P.q i := by unfold k q; ring
  refine ⟨P.q i,P.k i,hk,hk',hs,?_⟩
  have hq : P.r i/2 * (P.D i^3/P.N i) = P.q i := by
    have h' : P.D i * P.K i = 2*(P.q i:ℝ) := by unfold D K; exact_mod_cast hs
    unfold r u
    field_simp
    linarith
  have hc := constant_bound hh.1 hh.2.1 hh.2.2 hi.2.2.2.2 hk hs
  have hh' := mul_le_mul_of_nonneg_right h (show 0 ≤ P.D i^3/P.N i by positivity)
  refine hh'.trans (le_trans (le_of_eq ?_) hc)
  rw [mul_right_comm,hq]
  rfl

end Scale

end Growing

open Growing

/-- Even degrees nearest below four times the density scale attain the leading exponent. -/
theorem growingProfiles (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∃ q k : ℕ, 1 ≤ k ∧ 8*k ≤ d i ∧ d i*k = 2*q ∧
      (2-ε) * ((d i:ℝ)^3/n i) ≤ constantRate (n i) (d i) (m i) q k := by
  let P : Scale := ⟨n,d,m,4,by norm_num,hn,hd,hp⟩
  have hx' : Tendsto P.x atTop (𝓝 0) := hx
  have hy := (P.r_limit.mul hx').congr' (show (fun i => P.r i * P.x i) =ᶠ[atTop] P.y
    from P.y_ratio.mono fun _ h => h.symm)
  rw [mul_zero] at hy
  have h := (P.r_limit.div_const 2).mul (P.lower_limit.sub (P.density_limit hx'))
  rw [show P.α = 4 by rfl, sub_zero,add_sub_cancel_right] at h
  norm_num at h
  intro ε hε
  exact P.realize (2-ε) (hy.eventually (eventually_le_nhds (by norm_num)))
    ((h.eventually_const_lt (sub_lt_self _ hε)).mono fun _ hi => hi.le)

/-- A positive exponential rate uniformly up to half the vertex count. -/
theorem denseProfiles (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop) :
    ∀ᶠ i in atTop, ∃ q k : ℕ, 1 ≤ k ∧ 8*k ≤ d i ∧ d i*k = 2*q ∧
      Real.exp (-64) * ((d i:ℝ)^3/n i) ≤ constantRate (n i) (d i) (m i) q k := by
  let P : Scale := ⟨n,d,m,Real.exp (-64),Real.exp_pos _,hn,hd,hp⟩
  have ha : P.α < 1/4 := by
    change Real.exp (-64) < 1/4
    rw [Real.exp_neg, ← one_div, div_lt_div_iff_of_pos_left (by positivity)
      (by positivity) (by norm_num)]
    linarith [Real.add_one_le_exp 64]
  have hy := P.eighth ha
  have h := (P.r_limit.div_const 2).mul (P.lower_limit.sub_const 40)
  have hb : Real.exp (-64) < P.α/2*(1+Real.log 4-Real.log P.α-40) := by
    rw [show P.α = Real.exp (-64) by rfl, Real.log_exp]
    have h₁ := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
    nlinarith [Real.exp_pos (-64)]
  refine P.realize _ hy ?_
  filter_upwards [P.shape,hy,h.eventually_const_lt hb] with i hi hy' hh
  have hρ := density_ceiling (div_nonneg hi.2.1.le hi.1.le) hi.2.2.2.1 hy'
  have hr : 0 ≤ P.r i := div_nonneg (Nat.cast_nonneg _) hi.2.2.1.le
  exact hh.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hρ _) (by positivity))

end EdgeOrders
