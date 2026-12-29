module

public import EdgeOrders.CliqueSums
public import EdgeOrders.GridDeficit

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

namespace Cost

variable {n d m q t : ℕ}

theorem time_bound (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (ht : 1 ≤ t) (ht' : t ≤ m) :
    meanRatio m d t ≤ (d:ℝ)/n ∧ (d:ℝ)/n ≤ 1/2 ∧ 0 < 1-meanRatio m d t ∧
    1 ≤ (1-meanRatio m d t)*(1+2*((d:ℝ)/n)) := by
  obtain ⟨hm,hmd⟩ := Grid.size_bounds hd hs he
  have hn := (Grid.shape hd hs).1
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have he' : (n:ℝ)*d = 2*m := by exact_mod_cast he
  have hs' : 2*(d:ℝ) ≤ n := by exact_mod_cast hs
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hx : (d:ℝ)/n ≤ 1/2 := by
    rw [div_le_iff₀ hn]
    linarith
  have hz : meanRatio m d t ≤ (d:ℝ)/n := by
    refine (ratioBounds m d t t (by omega) hm hmd ht le_rfl ht').2.1.trans ?_
    rw [div_le_div_iff₀ (by linarith) hn]
    nlinarith [congrArg (fun x => (d:ℝ)*x) he']
  refine ⟨hz,hx,by linarith,?_⟩
  have h0 : 0 ≤ (d:ℝ)/n := by positivity
  nlinarith

private theorem baseline (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (hq : 1 ≤ q) (ht : q ≤ m) :
    4*(q:ℝ)^2/m + 1 - cliqueLoss n d m q ≤
      Real.log (regularScale n d m) + ∑ i ∈ Ioc q m, -Real.log (1-meanRatio m d i) := by
  have h1 : ∑ i ∈ Ioc 0 q, -Real.log (1-meanRatio m d i) ≤ 2*q*((d:ℝ)/n) := by
    calc
      _ ≤ ∑ _ ∈ Ioc 0 q, 2*((d:ℝ)/n) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi',hi''⟩ := mem_Ioc.mp hi
        obtain ⟨_,_,hp,hx⟩ := time_bound hd hs he hi' (hi''.trans ht)
        have hu := (inv_le_iff_one_le_mul₀ hp).mpr (hx.trans_eq (mul_comm _ _))
        have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
        rw [Real.log_inv] at hl
        linarith
      _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]; ring
  have h2 := (abs_le.mp (gridDeficit n d m hd hs he)).1
  unfold meanLog at h2
  rw [← sum_Ioc_consecutive (fun i => -Real.log (1-meanRatio m d i)) (Nat.zero_le q) ht] at h2
  have h3 := mul_le_mul_of_nonneg_left (harmonic m (hq.trans ht))
    (Grid.shape hd hs).2.2.1.le
  unfold Grid.rho at h3
  unfold cliqueLoss
  linarith only [h1,h2,h3]

theorem count_gap (hq : 1 ≤ q) (ht : q < t) :
    0 < pairCount t - pairCount q ∧ 0 < 1 - ((q:ℝ)/t)^2 ∧
    4*q+(t-q:ℝ) ≤ 2*t+2*q-1 ∧
    pairCount t - pairCount q = (t-q:ℝ)*(2*t+2*q-1) := by
  have hp : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have ht' : (q:ℝ)+1 ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  unfold pairCount
  refine ⟨by nlinarith,?_,by linarith,by ring⟩
  rw [sub_pos,div_pow,div_lt_one (by positivity)]
  nlinarith

private theorem correction (hq : 1 ≤ q) (ht : q < t) :
    (pairCount t - pairCount q)/pairCount t ≤
      (1-((q:ℝ)/t)^2)*Real.exp (q/(t:ℝ)^2) := by
  have hp : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have ht' : (q:ℝ)+1 ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have h2 : 0 < 2*(t:ℝ)-1 := by linarith
  have h0 : (q:ℝ)/((2*(t:ℝ)-1)*(t+q:ℝ)) ≤ q/(t:ℝ)^2 := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h1 : 1 + (q:ℝ)/((2*(t:ℝ)-1)*(t+q:ℝ)) ≤ Real.exp (q/(t:ℝ)^2) := by
    linarith [Real.add_one_le_exp (q/(t:ℝ)^2)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (count_gap hq ht).2.1.le)
  rw [div_eq_iff (pairCount_pos (hq.trans ht.le)).ne']
  unfold pairCount
  have hD : 0 < (2*(t:ℝ)-1)*(t+q:ℝ) := by positivity
  rw [one_add_div hD.ne',← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff hD.ne']
  field_simp
  ring

private theorem rank (hq : 1 ≤ q) (ht : q < t) {a z y : ℝ} (hz : 0 < 1-z)
    (hy : 0 ≤ y) (ha : 0 < pairCount t - a)
    (h : pairCount t - a ≤ (pairCount t - pairCount q)*(1-z)*(1+y)) :
    Real.exp (-Real.log (1-z) - q/(t:ℝ)^2 - Real.log (1+y)) *
      (1-((q:ℝ)/t)^2)⁻¹ ≤ (1-a/pairCount t)⁻¹ := by
  have ht' := pairCount_pos (hq.trans ht.le)
  have hy' : 0 < 1+y := by positivity
  have hu := (count_gap hq ht).2.1
  have hb : 0 < 1-a/pairCount t := sub_pos.mpr ((div_lt_one ht').mpr (by linarith))
  rw [show -Real.log (1-z) - q/(t:ℝ)^2 - Real.log (1+y) =
      -(Real.log (1-z) + q/(t:ℝ)^2 + Real.log (1+y)) by ring,
    Real.exp_neg,Real.exp_add,Real.exp_add,Real.exp_log hz,Real.exp_log hy',
    ← mul_inv,inv_le_inv₀ (by positivity) hb]
  calc
    _ = (pairCount t - a)/pairCount t := by field_simp
    _ ≤ (pairCount t - pairCount q)/pairCount t * ((1-z)*(1+y)) := by
      exact (div_le_div_of_nonneg_right h ht'.le).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (correction hq ht) (by positivity)).trans_eq (by ring)

theorem aggregate (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (hp : 1 ≤ q) (ht : 2*q ≤ m) (a : ℕ → ℝ) (y : ℝ → ℝ) (L : ℝ)
    (hy : ∀ u, 0 < u → 0 ≤ y u)
    (hl : (∑ t ∈ Ioc q m, Real.log (1 + y (t-q:ℝ))) ≤ L)
    (ha : ∀ t ∈ Ioc q m, 0 < pairCount t - a t ∧
      pairCount t - a t ≤ (pairCount t - pairCount q)*(1-meanRatio m d t)*(1+y (t-q:ℝ))) :
    Real.exp (cliqueRate m q - cliqueLoss n d m q - L) ≤ cliqueValue n d m q
      (∏ t ∈ Ioc q m, (1-a t/pairCount t)⁻¹) := by
  let b (t : ℕ) := -Real.log (1-meanRatio m d t) - q/(t:ℝ)^2 - Real.log (1+y (t-q:ℝ))
  have h₁ : Real.exp (∑ t ∈ Ioc q m, b t)*singularProduct q m ≤
      ∏ t ∈ Ioc q m, (1-a t/pairCount t)⁻¹ := by
    rw [Real.exp_sum,singularProduct,← prod_mul_distrib]
    refine prod_le_prod₀ (fun t h => ?_) (fun t h => ?_)
    · exact mul_nonneg (Real.exp_pos _).le
        (inv_pos.mpr (count_gap hp (mem_Ioc.mp h).1).2.1).le
    obtain ⟨hu,hv⟩ := mem_Ioc.mp h
    exact rank hp hu (time_bound hd hs he (hp.trans hu.le) hv).2.2.1
      (hy _ (sub_pos.mpr (Nat.cast_lt.mpr hu))) (ha t h).1 (ha t h).2
  have h₂ := baseline hd hs he hp (show q ≤ m by omega)
  have h₃ : (∑ t ∈ Ioc q m, q/(t:ℝ)^2) ≤ 1 := by
    simp only [div_eq_mul_inv,← mul_sum]
    have h := squareTail q m hp
    simp only [one_div] at h
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  have hb : cliqueRate m q - cliqueLoss n d m q - L ≤
      cliqueRate m q - 4*(q:ℝ)^2/m + (Real.log (regularScale n d m) + ∑ t ∈ Ioc q m, b t) := by
    simp only [b,sum_sub_distrib]
    linarith only [h₂,h₃,hl]
  have hreg := (gridScale n d m (by omega) hs he).1
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpair := pairings_pos q
  refine (Real.exp_le_exp.mpr hb).trans ?_
  rw [Real.exp_add,Real.exp_add,Real.exp_log hreg,cliqueValue]
  refine (mul_le_mul_of_nonneg_right (cliqueFactor m q hp ht) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ (by positivity))
  ring

private theorem absorb {B z K H r : ℝ} (hk : 0 ≤ K) (hr : 0 < r) (hb : r ≤ B)
    (hz : 1 ≤ (1-z)*H) :
    K ≤ B*(1-z)*(H*K*(1/r)) := by
  have h₁ := le_mul_of_one_le_right hk hz
  have h₂ := mul_le_mul_of_nonneg_right hb (hk.trans h₁)
  rw [one_div, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hr]
  linear_combination h₂ + r*h₁

theorem relative (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (hq : 1 ≤ q) (ht : q < t) (ht' : t ≤ m) (a X Y H r : ℝ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 < r) (hb : r ≤ pairCount t - pairCount q)
    (hh : 1 ≤ (1-meanRatio m d t)*H)
    (ha : pairCount t - a ≤ (pairCount t - pairCount q)*(1-meanRatio m d t) + X + Y*t/m) :
    pairCount t - a ≤ (pairCount t - pairCount q)*(1-meanRatio m d t) *
      (1 + (H*X*(1/r) + (2*Y/m)*(1/(t-q:ℝ)))) := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have ht₁ : (q:ℝ) < t := by exact_mod_cast ht
  have ht₀ : 0 < (t:ℝ) := by linarith
  have hgap : (t-q:ℝ)*t ≤ pairCount t - pairCount q := by
    rw [(count_gap hq ht).2.2.2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  obtain ⟨h1,h2,_⟩ := time_bound hd hs he (hq.trans ht.le) ht'
  have h3 : 1 ≤ (1-meanRatio m d t)*2 := by linarith
  have hX := absorb hx hr hb hh
  have hY := absorb (show 0 ≤ Y*t/m by positivity)
    (mul_pos (sub_pos.mpr ht₁) ht₀) hgap h3
  rw [show 2*(Y*t/m)*(1/((t-q:ℝ)*t)) = (2*Y/m)*(1/(t-q:ℝ)) by
    rw [one_div,one_div,mul_inv_rev]
    field_simp] at hY
  linarith only [ha,hX,hY]

end Cost

end EdgeOrders
