module

public import CliqueSubdivisions.ForestAtom

/-! Local control on the product of the Poisson and Borel factors gives
the inverse square root of n times the saddle parameter in the central range. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {z y N s K l : ℝ}

private lemma local_scale (hN : 0 < N) (hz : 0 < z) (hl : N*z^2/16 ≤ l) :
    N*√z ≤ 4*√l*√(N/z) := by
  have hl' : 0 < l := lt_of_lt_of_le (by positivity) hl
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hz.le,sq_sqrt hl'.le,sq_sqrt (by positivity)]
  field_simp
  linarith only [hl]

private lemma remote_scale (hN : 0 < N) (hz : 0 < z) (hg : 1 ≤ N*z^3)
    (hl : N*z^2/16 ≤ l) : N*√z ≤ 1024*√l*l^2 := by
  have hl' : 0 < l := lt_of_lt_of_le (by positivity) hl
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hz.le,sq_sqrt hl'.le]
  have hh := one_le_pow₀ hg (n := 3)
  linarith only [pow_le_pow_left₀ (by positivity) hl 5,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ N^2*z by positivity)]

private lemma large_scale (hN : 0 < N) (hz : 0 < z)
    (hs : N*z^2/32 ≤ s) (hK : 0 < K) (hk : s ≤ 4*K*z) (hy : 1/2 ≤ y) :
    s * √(N/z) ≤ 64*K * √(K*y) := by
  have hy' : 0 < y := by linarith only [hy]
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h₀ : N*z ≤ 128*K := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [hs,hk]
  refine (mul_le_mul_of_nonneg_right hk (sqrt_nonneg (N/z))).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,sq_sqrt (show 0 ≤ N/z by positivity),sq_sqrt (show 0 ≤ K*y by positivity)]
  field_simp
  linarith only [h₀,mul_le_mul_of_nonneg_left hy hK.le]

private lemma small_scale (hN : 0 < N) (hz : 0 < z) (hg : 1 ≤ N*z^3)
    (hs : N*z^2/32 ≤ s) (hK : 0 < K) (hk : 4*K*z ≤ s) (hy : 1/2 ≤ y) :
    K * √(N/z) ≤ 8192*s^3 * √(K*y) := by
  have hy' : 0 < y := by linarith only [hy]
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h₀ : N ≤ 33554432*s^5*z^2 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 5)
      (sq_nonneg z),mul_le_mul_of_nonneg_left (one_le_pow₀ hg (n := 4)) hN.le]
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,sq_sqrt (show 0 ≤ N/z by positivity),sq_sqrt (show 0 ≤ K*y by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₀ hK.le,
    mul_le_mul_of_nonneg_right hk (show 0 ≤ s^5*z by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ s^6*z by positivity),
    show 0 ≤ s^6*z by positivity]

lemma local_borel (hN : 0 < N) (hz : 0 < z) (hg : 1 ≤ N*z^3)
    (hy : 1/2 ≤ y) (hy' : y ≤ 1) (hd : 1-y ≤ 2*z)
    {a : ℕ} (ha : N*z^2/32 ≤ a) (t : ℕ) :
    borel a t y * √(N/z) ≤ 16777216 := by
  have ha' : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ha
  let K := (a:ℝ)+t
  have hy₀ : 0 < y := by linarith
  have hK : 0 < K := by unfold K; positivity
  have hKy : 0 < K*y := by positivity
  rw [borel_atom (by exact_mod_cast ha')]
  change (a:ℝ)/K*poissonAtom (K*y) t * _ ≤ _
  by_cases hk : (a:ℝ) ≤ 4*K*z
  · have hl := mul_le_mul_of_nonneg_left (large_scale hN hz ha hK hk hy)
      (Histogram.atom_nonneg hKy.le t)
    have hu := mul_le_mul_of_nonneg_left (atom_upper hKy t) hK.le
    field_simp
    linarith only [hl,hu,hK]
  have ht : (a:ℝ)/2 ≤ K*y-t := by
    have hl := mul_le_mul_of_nonneg_left hd hK.le
    unfold K at hl hk ⊢
    linarith only [hl,hk]
  have hu := atom_lower_tail ha' (show (a:ℝ) ≤ K from le_add_of_nonneg_right (by positivity))
    hKy (mul_le_of_le_one_right hK.le hy') ht
  have hl := small_scale hN hz hg ha hK (not_le.mp hk).le hy
  field_simp
  apply le_of_mul_le_mul_left _ hK
  linarith only [mul_le_mul_of_nonneg_left hl
    (show 0 ≤ a*poissonAtom (K*y) t from mul_nonneg ha'.le (Histogram.atom_nonneg hKy.le _)),hu]

lemma atom_borel (hN : 0 < N) (hz : 0 < z) (hg : 1 ≤ N*z^3)
    (hl : N*z^2/16 ≤ l) (hy : 1/2 ≤ y) (hy' : y ≤ 1) (hd : 1-y ≤ 2*z)
    (a t : ℕ) : poissonAtom l a * borel a t y ≤ 134217728/(N*√z) := by
  have hpos : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hy₀ : 0 ≤ y := by linarith
  have hp := Histogram.atom_nonneg hpos.le a
  have hb := borel_nonneg hy₀ a t
  rw [le_div_iff₀ (by positivity)]
  by_cases ha : l/2 ≤ (a:ℝ)
  · refine (mul_le_mul_of_nonneg_left (local_scale hN hz hl) (mul_nonneg hp hb)).trans ?_
    have h := local_borel hN hz hg hy hy' hd (show N*z^2/32 ≤ a by linarith only [ha,hl]) t
    linarith only [mul_le_mul (atom_upper hpos a) h (mul_nonneg hb (sqrt_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2)]
  refine (mul_le_mul (mul_le_of_le_one_right hp (borel_one hy₀ a t))
    (remote_scale hN hz hg hl) (by positivity) hp).trans ?_
  linarith only [atom_far hpos (k := a) (fun h => ha h.1)]

lemma tilt_lower {x : ℝ} (hx : 0 ≤ x) (h : ℝ) : x^2/2 ≤ tilt x h := by
  have hh := mul_le_mul_of_nonneg_left (expo_lower (show 0 ≤ x*exp h by positivity))
    (exp_pos (-2*h)).le
  unfold tilt
  refine le_trans (le_of_eq ?_) hh
  rw [mul_pow,← exp_natCast_mul]
  norm_num
  rw [exp_neg]
  field_simp

lemma rate_lower {x w c : ℝ} (hN : 0 < N) (hz : 0 < z) (hw : 0 < w)
    (hc : c = N*w) (hc' : c ≤ 2) (hx : 3*z/4 ≤ x) (hy : 1/2 ≤ y) (h : ℝ) :
    N*z^2/16 ≤ rate w x y h := by
  have hx' : 0 < x := by linarith only [hz,hx]
  have hr := tilt_lower hx'.le h
  have hl : N/4 ≤ y/w := by
    rw [le_div_iff₀ hw]
    linarith only [hc,hc',hy]
  exact le_trans (by nlinarith only [pow_le_pow_left₀ (by positivity) hx 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) hN.le,
    show 0 ≤ N*z^2 by positivity]) (mul_le_mul hl hr (by positivity) (by positivity))

lemma strip_local {n m : ℕ} {x w c : ℝ} (hn : 0 < n) (hz : 0 < z) (hg : 1 ≤ n*z^3)
    (hw : 0 < w) (hc : c = n*w) (hc' : c ≤ 2)
    (hx : 3*z/4 ≤ x) (hxx : x^2 = 2*m*w)
    (hy : 1/2 ≤ y) (hy' : y ≤ 1) (hd : 1-y ≤ 2*z) (h : ℝ) :
    strip n m w h ≤ 2415919104 * exp 3 * exp (action c x y h / w) / √(n*z) := by
  have hN : 0 < (n:ℝ) := by positivity
  have hl := rate_lower hN hz hw hc hc' hx hy h
  have hm := strip_upper hw (by linarith only [hz,hx]) hxx
    (by linarith only [hy]) hy' hn hc hc' h (R := 134217728/((n:ℝ)*√z))
    (by positivity) (atom_borel hN hz hg hl hy hy' hd)
  refine hm.trans_eq ?_
  rw [sqrt_mul hN.le]
  field_simp
  rw [sq_sqrt hN.le]
  ring

end

end CliqueSubdivisions.Forest
