module

public import MayerRatios.Decay

@[expose] public section

namespace MayerRatios.Away

open Filter Topology Finset
open scoped Classical
noncomputable section

open Negative

/-- Integrating the differential inequality for the reciprocal power of the density. -/
private lemma radial {U : ℝ → ℝ} {r c : ℝ} {d : ℕ} (hc : 0 < c)
    (hp : ∀ t ∈ Set.Ico 0 r, 0 < U t)
    (ho : ∀ t : ℝ, 0 ≤ t → t < r →
      ∃ a : ℝ, HasDerivAt U a t ∧ c * (U t)^(d+2) ≤ a)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x < r) :
    (r-x) * (U x)^(d+1) ≤ ((d+1:ℝ)*c)⁻¹ := by
  let K := (d+1:ℝ)*c
  have hK : 0 < K := by unfold K; positivity
  let F := fun t => ((U t)^(d+1))⁻¹ + t*K
  have hm : AntitoneOn F (Set.Ico 0 r) := by
    refine decreasing _ (fun t ht => ?_)
    have hu := hp t ht
    obtain ⟨a,ha,h⟩ := ho t ht.1 ht.2
    refine ⟨_,?_,((ha.pow (d+1)).inv (pow_pos hu _).ne').add
      ((hasDerivAt_id' t).mul_const K)⟩
    rw [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_succ,one_mul,neg_div,neg_add_eq_sub,sub_nonpos,
      le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ (d+1:ℝ) * U t^d))
    unfold K
    rw [← pow_mul, show (d+1)*2 = d+(d+2) by omega,pow_add]
    ring
  have h : r*K ≤ F x := by
    have t : Tendsto (fun s => s*K) (𝓝[<] r) (𝓝 (r*K)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    refine le_of_tendsto t ?_
    filter_upwards [Ico_mem_nhdsLT hx'] with y hy
    have hy' : y ∈ Set.Ico 0 r := ⟨hx.trans hy.1,hy.2⟩
    exact (le_add_of_nonneg_left
      (inv_pos.mpr (pow_pos (hp y hy') (d+1))).le).trans (hm ⟨hx,hx'⟩ hy' hy.1)
  have hu := hp x ⟨hx,hx'⟩
  unfold F at h
  change _ ≤ K⁻¹
  field_simp at h ⊢
  linarith

private lemma scaled {u : ℕ → ℝ} {d : ℕ} {r s C : ℝ}
    (hb : ∀ x, 0 ≤ x → x < r → (r-x) * (stepSeries u x)^(d+1) ≤ C^(d+1))
    (hC : 0 ≤ C) (hs : 0 < s) (hs' : s^(d+1) ≤ r) :
    s * stepSeries u (r-s^(d+1)) ≤ C := by
  refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) hC ?_
  rw [mul_pow]
  have h := hb _ (sub_nonneg.mpr hs') (sub_lt_self _ (pow_pos hs (d+1)))
  rwa [sub_sub_cancel] at h

/-- Parameterizing the distance to the edge by a power avoids differentiating at the edge. -/
private lemma increment {u : ℕ → ℝ} {d : ℕ} {r t C : ℝ}
    (hd : 0 < d) (hu : ∀ n, 0 ≤ u n)
    (hs : ∀ x ∈ Set.Ico 0 r, Summable (fun n => u n * x^n))
    (hb : ∀ x, 0 ≤ x → x < r → (r-x) * (stepSeries u x)^(d+1) ≤ C^(d+1))
    (hC : 0 ≤ C) (M : ℕ) (ht : 0 < t) (ht' : t^(d+1) ≤ r) :
    partialPressure u M r ≤ partialPressure u M (r-t^(d+1)) + ((d+1:ℝ)*C)*t^d := by
  let F (s : ℝ) := partialPressure u M (r-s^(d+1)) + ((d+1:ℝ)*C)*s^d
  have fd (s : ℝ) : HasDerivAt F
      ((∑ n ∈ range M, u n * (r-s^(d+1))^n) * (-((d+1:ℝ)*s^d)) +
        ((d+1:ℝ)*C) * (d*s^(d-1))) s := by
    have h := ((partial_deriv u M _).comp s ((hasDerivAt_pow (d+1) s).const_sub r)).add
      ((hasDerivAt_pow d s).const_mul ((d+1:ℝ)*C))
    rw [Nat.add_sub_cancel,Nat.cast_succ] at h
    exact h
  have hm : MonotoneOn F (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (fd s).continuousAt.continuousWithinAt)
      (fun s _ => (fd s).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro s hs'
    have sp := hs'.1
    have sl := (pow_le_pow_left₀ sp.le hs'.2.le (d+1)).trans ht'
    let x := r-s^(d+1)
    have hx : x ∈ Set.Ico 0 r :=
      ⟨sub_nonneg.mpr sl,sub_lt_self _ (pow_pos sp (d+1))⟩
    have h : s * (∑ n ∈ range M, u n * x^n) ≤ C :=
      (mul_le_mul_of_nonneg_left ((hs x hx).sum_le_tsum _
        fun n _ => mul_nonneg (hu n) (pow_nonneg hx.1 _)) sp.le).trans (scaled hb hC sp sl)
    have hc := h.trans (le_mul_of_one_le_right hC
      (show (1:ℝ) ≤ d by exact_mod_cast hd))
    have hh := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (d+1:ℝ) * s^(d-1))
    rw [(fd s).deriv]
    have hs₁ : s^d = s^(d-1)*s := by rw [← pow_succ,Nat.sub_add_cancel hd]
    unfold x at hh
    rw [hs₁]
    linarith only [hh]
  have h := hm (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht.le
  simpa only [F,zero_pow hd.ne',zero_pow (Nat.succ_ne_zero d),sub_zero,mul_zero,add_zero] using h

private lemma truncate {u : ℕ → ℝ} {r x h : ℝ} {N M : ℕ}
    (hu : ∀ n, 0 ≤ u n) (hs : Summable (fun n => u n * x^n))
    (hx : 0 ≤ x) (hxr : x ≤ r) (hh : 0 ≤ h) (hn : h*N = r) (hm : N ≤ M) :
    partialPressure u M x ≤ partialPressure u N r + h * stepSeries u x := by
  unfold partialPressure
  rw [← sum_range_add_sum_Ico _ hm]
  refine add_le_add (sum_le_sum fun n _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxr _) (hu n)) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (Ico N M) fun n _ => mul_nonneg (hu n) (pow_nonneg hx _)) hh)
  rw [mul_sum]
  refine sum_le_sum fun n hnm => ?_
  have h₀ : (N:ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hnm).1
  have h₁ : x ≤ h*(n+1:ℝ) := by
    rw [← hn] at hxr
    exact hxr.trans (mul_le_mul_of_nonneg_left (by linarith) hh)
  rw [div_le_iff₀ (by positivity),pow_succ]
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg (hu n) (pow_nonneg hx n))]

private lemma tail {u : ℕ → ℝ} {d : ℕ} {r C : ℝ}
    (hd : 0 < d) (hu : ∀ n, 0 ≤ u n) (hr : 0 < r)
    (hs : ∀ x ∈ Set.Ico 0 r, Summable (fun n => u n * x^n))
    (he : Summable (fun n => u n * r^(n+1) / (n+1:ℝ)))
    (hb : ∀ x, 0 ≤ x → x < r → (r-x) * (stepSeries u x)^(d+1) ≤ C^(d+1))
    (hC : 0 ≤ C) (N : ℕ) (hN : 1 ≤ N) :
    (edgePressure u r - partialPressure u N r)^(d+1) * (N:ℝ)^d ≤
      ((d+2:ℝ)*C)^(d+1) * r^d := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn := zero_lt_one.trans_le hp
  let t := (r/N) ^ ((↑(d+1:ℕ) : ℝ)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^(d+1) = r/N := Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero d)
  have htr : t^(d+1) ≤ r := ht'.le.trans (div_le_self hr.le hp)
  have htn : t^(d+1)*N = r := by rw [ht',div_mul_cancel₀ _ hn.ne']
  let x := r-t^(d+1)
  have hx : x ∈ Set.Ico 0 r := ⟨sub_nonneg.mpr htr,sub_lt_self _ (pow_pos ht _)⟩
  have hl : edgePressure u r - partialPressure u N r ≤ ((d+2:ℝ)*C)*t^d := by
    rw [sub_le_iff_le_add]
    refine le_of_tendsto he.hasSum.tendsto_sum_nat ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    have hcut := truncate hu (hs x hx) hx.1 hx.2.le (pow_pos ht _).le htn hM
    have hbound := mul_le_mul_of_nonneg_left (scaled hb hC ht htr) (pow_pos ht d).le
    unfold x at hcut
    refine (increment hd hu hs hb hC M ht htr).trans ?_
    rw [pow_succ t d] at hcut hbound ⊢
    linarith only [hcut,hbound]
  have he' : 0 ≤ edgePressure u r - partialPressure u N r :=
    sub_nonneg.mpr (he.sum_le_tsum _ fun n _ =>
      div_nonneg (mul_nonneg (hu n) (pow_pos hr _).le) (by positivity))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he' hl (d+1))
    (pow_nonneg (Nat.cast_nonneg N) d)).trans (le_of_eq ?_)
  rw [mul_pow,← pow_mul, Nat.mul_comm d, pow_mul, mul_assoc,← mul_pow,htn]

lemma dimension_tail {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (ode : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x < (growth f)⁻¹ →
      ∃ a : ℝ, HasDerivAt (stepSeries (rooted f)) a x ∧
        c * (stepSeries (rooted f) x)^(d+2) ≤ a) :
    let r := (growth f)⁻¹
    let u := rooted f
    ∃ B : ℝ, 0 < B ∧
      (∀ x : ℝ, 0 ≤ x → x < r → (r-x) * (stepSeries u x)^(d+1) ≤ B) ∧
      ∀ N : ℕ, 1 ≤ N →
        (edgePressure u r - ∑ n ∈ Finset.range N, u n * r^(n+1) / (n+1:ℝ))^(d+1) *
          (N:ℝ)^d ≤ B := by
  intro r u
  obtain ⟨c,hc,ho⟩ := ode
  have hg : 0 < growth f := Real.exp_pos _
  have hr : 0 < r := inv_pos.mpr hg
  have hu := (growthBounds hd hf).2.2.1
  have hs := fun x (hx : x ∈ Set.Ico 0 r) => series_sum hg hu hx.1 hx.2
  let C := ((d+1:ℝ)*c)⁻¹ ^ ((↑(d+1:ℕ) : ℝ)⁻¹)
  have hC : 0 < C := by unfold C; positivity
  have h : ∀ x, 0 ≤ x → x < r → (r-x) * (stepSeries u x)^(d+1) ≤ C^(d+1) := by
    unfold C
    rw [Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero d)]
    exact radial hc (fun t ht => (hs t ht).2) ho
  refine ⟨max (C^(d+1)) (((d+2:ℝ)*C)^(d+1)*r^d),by positivity,?_,?_⟩
  · exact fun x hx hx' => (h x hx hx').trans (le_max_left _ _)
  · exact fun N hN => (tail hd (fun n => zero_le_one.trans (hu n).1) hr
      (fun x hx => (hs x hx).1) (edgeSum hd hf).1 h hC.le N hN).trans (le_max_right _ _)

end
end MayerRatios.Away
