module

public import SparseColours.SlopeFinite

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ.Slope

open Filter Topology
open Real (sqrt exp)

variable {q n : ℕ} {s t x y D : ℝ}

lemma iid_budget [NeZero q] (hq : 3 ≤ q) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    (x < threshold q s →
      Tendsto (fun n => iidGood q n (budget s n) (budget x n)) atTop (𝓝 1)) ∧
    (threshold q s < x →
      Tendsto (fun n => iidGood q n (budget s n) (budget x n)) atTop (𝓝 0)) := by
  obtain ⟨R,hR⟩ := exists_nat_gt (max s x)
  have hR₁ := (max_lt_iff.mp hR).1
  have hR₂ := (max_lt_iff.mp hR).2
  let Γ := horizon q R
  have hR' : R ≤ Γ := by
    have hh : 1 ≤ 4*q := by omega
    unfold Γ horizon
    exact (show R ≤ q+R+1 by omega).trans (Nat.le_mul_of_pos_left _ hh)
  let r := budget s
  let P := fun n (k : ℕ) => cdf (iidHit q (r n) (L:=Γ*n) (n:=n)) k
  obtain ⟨D,_,hd⟩ := capped_variance Γ
  have hv : ∀ᶠ n in atTop, CrossLaw (iidMean q Γ n (r n)) (D*Γ) n (P n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have := pair_nonempty (V:=Fin n) (by simpa)
    have hv' := hd (V:=Fin n) (by simpa) q hq (r n) (Γ*n) (by simp)
    rw [Nat.cast_mul,← mul_assoc] at hv'
    exact cross_law hv'
  have ht := crossing_both hv (iid_threshold hq hs hR₁.le).1 (budget_limit hx)
  have he : (fun n => 1 - P n (budget x n)) =ᶠ[atTop] fun n =>
      iidGood q n (budget s n) (budget x n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact iid_cdf q _ hn ((budget_le hR₂.le n).trans (Nat.mul_le_mul_right n hR'))
  refine ⟨fun h => ?_, fun h => (ht.2 h).congr' he⟩
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub (ht.1 h)
  rw [sub_zero] at hl
  exact hl.congr' he

lemma theta_range (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2*x) :
    0 ≤ 1-x/y ∧ 1-x/y ≤ 1/2 := by
  have hp := hx.trans_le hxy
  constructor
  · exact sub_nonneg.mpr ((div_le_one hp).mpr hxy)
  have ht : 1/2 ≤ x/y := (le_div_iff₀ hp).mpr (by linarith)
  linarith

lemma thin_budget (hy : 0 < y) (hx : 0 ≤ x) (n : ℕ) :
    (budget y (n+n):ℝ) * ((1-(1-x/y))/2) ≤ budget x n + 1 := by
  rw [sub_sub_cancel]
  have h := Nat.floor_le (show 0 ≤ y*((n+n:ℕ):ℝ) by positivity)
  have hc := mul_le_mul_of_nonneg_right h (show 0 ≤ x/y/2 by positivity)
  refine hc.trans (le_trans (le_of_eq ?_) (Nat.lt_floor_add_one (x*n)).le)
  push_cast
  field_simp
  ring

lemma parent_budget (hD : y ≤ D) (n : ℕ) :
    budget y (n+n) ≤ budget (2*D) n := by
  apply Nat.floor_mono
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg n)]

lemma large_parent (hD : 0 < D) (q : ℕ) :
    ∀ᶠ n in atTop, q ≤ budget (2*D) n := by
  have hm := Tendsto.const_mul_atTop (show 0 < 2*D by positivity)
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hm.eventually (eventually_ge_atTop (q:ℝ))] with n hn
  exact Nat.le_floor hn


lemma cost_limit [NeZero q] (hq : 3 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2*x) (hD : y ≤ D)
    (h₁ : x < threshold q s) (h₂ : threshold q t < y) :
    (q:ℝ)*(t-s) ≤ endpointTail q D ^ 2 * (y-x) := by
  have hy₀ := hx.trans_le hxy
  have hD₀ := hy₀.trans_le hD
  let θ := 1-x/y
  obtain ⟨hθ,hθ'⟩ := theta_range hx hxy hy
  have hsub := (iid_budget hq hs hx.le).1 h₁
  have hsup := (iid_budget hq ht hy₀.le).2 h₂
  have hd : Tendsto (fun n : ℕ => n+n) atTop atTop := tendsto_id.atTop_add_atTop tendsto_id
  have hm := (budget_limit hy₀.le).comp hd
  have hw := ((budget_limit ht).mul (hsup.const_sub 1)).comp hd
  have hr := (budget_limit hs).add ((budget_limit hx.le).mul (hsub.const_sub 1))
  have hz := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have he := (tendsto_const_nhds (x:=(1:ℝ)) |>.add
    (hm.const_mul 2)).div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  have hv := (((hr.add hz).add he).add (hm.div_atTop hn)).const_mul (q:ℝ)
  have hc := (hm.mul_const θ).mul ((endpoint_limit q hD₀.le).pow 2)
  have hu : (q:ℝ)*(t*(1-0)) ≤ q*(s+x*(1-1)+0+0+0) + y*θ*endpointTail q D^2 := by
    refine le_of_tendsto_of_tendsto (hw.const_mul (q:ℝ)) (hv.add hc) ?_
    filter_upwards [eventually_ge_atTop 2,large_parent hD₀ q] with n hn hM
    simpa only [Function.comp_apply,Nat.cast_add] using budget_finite q hn hθ hθ'
      (thin_budget hy₀ hx.le n) (parent_budget hD n) hM (budget s n) (budget t (n+n))
  rw [show y*θ = y-x by unfold θ; field_simp] at hu
  linarith only [hu]



variable [NeZero q] {R : ℝ}

lemma threshold_increasing (hq : 3 ≤ q) (hs : 0 ≤ s) (hst : s ≤ t) :
    threshold q s ≤ threshold q t := by
  obtain ⟨N,hN⟩ := exists_nat_ge t
  obtain ⟨_,_,hb⟩ := budget_curve q hq N
  linarith only [hst,(hb s t hs hst hN).1]

lemma local_chord (hq : 3 ≤ q) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ R)
    (hclose : threshold q t < 2*threshold q s) :
    (q:ℝ) * (t-s) ≤ endpointTail q (threshold q R) ^ 2 *
      (threshold q t - threshold q s) := by
  have hs' := (threshold_location q hq hs).1
  have hst' := threshold_increasing hq hs hst
  have ht' := threshold_increasing hq (hs.trans hst) ht
  have hd : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hx := hd.const_sub (threshold q s)
  have hy := hd.const_add (threshold q t)
  have hD := hd.const_add (threshold q R)
  rw [sub_zero] at hx
  rw [add_zero] at hy hD
  have hf := ((((endpoint_cont q).tendsto _).comp hD).pow 2).mul (hy.sub hx)
  refine ge_of_tendsto hf ?_
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  filter_upwards [hpos, hx.eventually_const_lt (by linarith : 0 < threshold q s),
    hy.eventually_lt (hx.const_mul 2) hclose] with d hd hx' hxy
  exact cost_limit hq hs (hs.trans hst) hx' (by linarith) hxy.le (by linarith)
    (by linarith) (by linarith)



/-- Chord estimate with a common upper density, obtained by subdivision
in the square root of the budget. -/
lemma endpoint_chord (hq : 3 ≤ q) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ R) :
    (q:ℝ)*(t-s) ≤ endpointTail q (threshold q R)^2 * (threshold q t - threshold q s) := by
  obtain ⟨K,hK⟩ := exists_nat_ge R
  obtain ⟨C,hC,hb⟩ := budget_curve q hq K
  let δ := 1/(2*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hCδ : C * δ = 1/2 := by unfold δ; field_simp
  have hshort (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb' : b ≤ R)
      (h : sqrt b - sqrt a ≤ δ) :
      (q:ℝ)*(b-a) ≤ endpointTail q (threshold q R)^2 * (threshold q b - threshold q a) := by
    refine local_chord hq ha hab hb' ?_
    linarith only [(threshold_location q hq ha).1,(hb _ _ ha hab (hb'.trans hK)).2,
      mul_le_mul_of_nonneg_left h hC.le,hCδ]
  obtain ⟨N,hN⟩ := exists_nat_ge ((sqrt t - sqrt s)/δ)
  rw [div_le_iff₀ hδ] at hN
  induction N generalizing t with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hN
    exact hshort s t hs hst ht (hN.trans hδ.le)
  | succ N ih =>
    by_cases hd : sqrt t - sqrt s ≤ δ
    · exact hshort s t hs hst ht hd
    let w := (sqrt t - δ)^2
    have hw : 0 ≤ sqrt t - δ := by linarith only [hd,Real.sqrt_nonneg s]
    have hsw : s ≤ w :=
      (Real.sq_sqrt hs).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg s)
        (show sqrt s ≤ sqrt t - δ by linarith only [hd]) 2)
    have hwt : w ≤ t :=
      (pow_le_pow_left₀ hw (sub_le_self _ hδ.le) 2).trans_eq (Real.sq_sqrt (hs.trans hst))
    have hw' : sqrt w = sqrt t - δ := Real.sqrt_sq hw
    rw [Nat.cast_succ] at hN
    have h₁ := ih hsw (hwt.trans ht) (by linarith only [hN,hw'])
    have h₂ := hshort w t (hs.trans hsw) hwt ht (by linarith only [hw'])
    linarith only [h₁,h₂]

lemma chord_strict (hq : 3 ≤ q) (hs : 0 ≤ s) (hst : s < t) :
    (q:ℝ) * (t-s) < threshold q t - threshold q s := by
  have hh := endpoint_chord hq hs hst.le le_rfl
  have ht := (threshold_location q hq (hs.trans hst.le)).1
  obtain ⟨hl,hu⟩ := endpoint_range hq (show 0 ≤ threshold q t by linarith)
  have hsq : endpointTail q (threshold q t)^2 < 1 := by
    nlinarith only [hl,hu]
  have hpos : 0 < threshold q t - threshold q s := by
    have hp : 0 < (q:ℝ)*(t-s) := mul_pos (by positivity) (sub_pos.mpr hst)
    by_contra! he
    exact (not_le_of_gt hp) (hh.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he))
  exact hh.trans_lt ((mul_lt_mul_of_pos_right hsq hpos).trans_eq (one_mul _))


end SparseColours.Occ.Slope
