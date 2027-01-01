module

public import ReceiverTest.DenseProxy

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C q d L r : ℝ} {h l : Bool → Effects n}

private lemma quad_change (x y b u v s t : ℝ) :
    (curvature x y b u v - (x*u^2 + y*v^2)) -
      (curvature x y b s t - (x*s^2 + y*t^2)) =
      ((slope x y b u v - x*u) + (slope x y b s t - x*s)) * (u-s) +
      ((slope y x b v u - y*v) + (slope y x b t s - y*t)) * (v-t) := by
  unfold curvature slope
  rw [mu_comm x y b]
  ring

def poissonTerm (x : Fin n → ℝ) (h l : Effects n) : Grid n :=
  fun i j => 2*poissonPart (x i) (sh h i j) - x i*(sh l i j)^2

lemma Setup.score_change (p : Setup x b c C q d L r)
    {Z : Grid n} (hf : ProxyFits x Z r h l) (f : Bool) (i j : Fin n) :
    |((sGrid x b (h f) i j - linGrid x (h f) i j) +
      (sGrid x b (l f) i j - linGrid x (l f) i j)) * (sh (h f) i j - sh (l f) i j)|
      ≤ 400*L*q^2*r^3 := by
  have hl := p.Lpos
  have hr := p.hr
  have hs : 10*r ≤ 1 := by linarith [p.rle]
  have h₁ := (p.est i j).score _ _ _ (hf.bounded f i j) (hf.bounded f j i) hs
  have h₂ := (p.est i j).score _ _ _ (hf.boundedLin f i j) (hf.boundedLin f j i) hs
  rw [abs_mul]
  apply (mul_le_mul ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (hf.diff f i j)
    (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

lemma Setup.transport_cell (p : Setup x b c C q d L r)
    {Z : Grid n} (hf : ProxyFits x Z r h l) (f : Bool) (i j : Fin n) :
    |2*logGrid x b (h f) i j - quadGrid x b (l f) i j -
      (poissonTerm x (h f) (l f) i j + poissonTerm x (h f) (l f) j i)|
      ≤ 1800*L*q^2*r^3 := by
  have hs : 10*r ≤ 1 := by linarith [p.rle]
  have h₀ := (p.est i j).transport _ _ _ (hf.bounded f i j) (hf.bounded f j i) hs
  have h₁ := p.score_change hf f i j
  have h₂ := p.score_change hf f j i
  have h₃ := quad_change (x i) (x j) b (sh (h f) i j) (sh (h f) j i)
    (sh (l f) i j) (sh (l f) j i)
  unfold sGrid linGrid at h₁ h₂
  unfold logGrid quadGrid poissonTerm
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,h₃]

lemma Setup.transport_diag (p : Setup x b c C q d L r)
    {Z : Grid n} (hf : ProxyFits x Z r h l) (f : Bool) (i : Fin n) :
    |poissonTerm x (h f) (l f) i i| ≤ 16300*L*q*r^2 := by
  have hs : 10*r ≤ 4 := by linarith [p.rle]
  have hl := p.Lpos
  have hq := p.qpos
  have hh := (Cell.remainder₂ ((hf.bounded f i i).trans hs)).trans
    (mul_le_mul_of_nonneg_left
      (sq_le_sq' (abs_le.mp (hf.bounded f i i)).1 (abs_le.mp (hf.bounded f i i)).2)
      (by norm_num : (0:ℝ) ≤ 81))
  have h₁ := mul_le_mul (p.xle i) hh (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (p.xle i)
    (sq_le_sq' (abs_le.mp (hf.boundedLin f i i)).1 (abs_le.mp (hf.boundedLin f i i)).2)
    (sq_nonneg _) (by positivity)
  have h₃ : 0 ≤ x i * (sh (l f) i i)^2 := mul_nonneg (p.reg.pos i).le (sq_nonneg _)
  rw [← abs_of_pos (p.reg.pos i), ← abs_mul] at h₁
  unfold Cell.R₂ Cell.R₁ at h₁
  rw [poissonTerm, poissonPart, abs_le]
  constructor <;> linarith only [abs_le.mp h₁,h₂,h₃]

lemma poisson_spread (x : Fin n → ℝ) (Z : Grid n) (h l : Effects n) :
    poissonValue x Z h - linValue x Z l =
      2*dot Z h - 2*dot Z l - (off (poissonTerm x h l) + ∑ i, poissonTerm x h l i i) := by
  rw [← mainDiagonal]
  simp only [poissonValue, linValue, poissonTerm, sum_sub_distrib, ← mul_sum]
  ring

lemma Setup.transport_error (p : Setup x b c C q d L r)
    (A : Digraph n) (hf : ProxyFits x (centeredArc x b A) r h l) (f : Bool) :
    |2*(shift x b A (h f) 0 - base x b A) - quadraticLog x b A (l f).1 (l f).2 -
      (poissonValue x (centeredArc x b A) (h f) - linValue x (centeredArc x b A) (l f))| ≤
      900*L*d^2*r^3 + 16300*L*d*r^2 := by
  have hl := p.Lpos
  have hr := p.hr
  have hu := abs_off (by positivity) _ (fun i j _ => p.transport_cell hf f i j)
  have hd := abs_sum_fin _ (p.transport_diag hf f)
  rw [offSub, offSub, offAdd, off_mul, reverse (poissonTerm x (h f) (l f))] at hu
  rw [shift_base p.reg.pos p.reg.bpos,quad_form,poisson_spread,p.hq,abs_le]
  constructor <;> linarith only [abs_le.mp hu, abs_le.mp hd]

def approximateError (n : ℕ) (q d r : ℝ) := n*d*q^2*r^2 + d^2*r^3 + d*r^2

lemma Setup.proxy_error (p : Setup x b c C q d L r)
    {A : Digraph n} (g : Good x b A d r)
    (hf : ProxyFits x (centeredArc x b A) r h l) (f : Bool) (hq : q ≤ r) :
    |difference x b A f - (poissonValue x (centeredArc x b A) (h f) -
      linValue x (centeredArc x b A) (l f))| ≤ 2*cost L * approximateError n q d r := by
  have hl := p.Lpos
  have hr := p.hr
  have hq' := p.qpos
  have pd := zero_lt_one.trans_le p.hd1
  have ph := p.profile_error hq'.le (hq.trans p.rone)
    (by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (p.rone.trans p.one) hq'.le)
    A (hf.valid f) (fun i j => (hf.bounded f i j).trans (by linarith [p.rle]))
    ((hf.fit f).match_corr p.hn) (fun i j _ => p.arc_residual _ (hf.bounded f) i j)
    (p.proxy_mutual g hf f hq)
  have pq := quadratic_bound p.reg A (hf.validLin f)
    ((hf.fitLin f).match_corr p.hn) (fun i j _ => p.lin_residual _ (hf.boundedLin f) i j)
  have hk : K c C * (n:ℝ)^2*q*(400*L*q*r)^2 ≤ cost L * (n*d*q^2*r^2) := by
    rw [p.hq]
    have ht : 160000 * K c C * L^2 ≤ cost L := by
      have hh := pow_le_pow_right₀ p.one (show 3 ≤ 5 by decide)
      unfold cost
      linarith only [mul_le_mul_of_nonneg_right p.hK (sq_nonneg L), hh,
        show 0 ≤ L^3 by positivity]
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (n:ℝ)^2*q^3*r^2 by positivity)]
  have hc := cost_ge p.one
  have hc' : 0 < cost L := by linarith
  have ht := mul_le_mul_of_nonneg_left p.rone (show 0 ≤ cost L*d^2*r^3 by positivity)
  have hd₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ d^2*r^3 by positivity)
  have hd₂ := mul_le_mul_of_nonneg_right hc (show 0 ≤ d*r^2 by positivity)
  rw [difference, approximateError,abs_le]
  constructor <;> linarith only [abs_le.mp ph,abs_le.mp (pq.trans hk),
    abs_le.mp (p.transport_error A hf f),ht,hd₁,hd₂,show 0 ≤ L*d^2*r^3 by positivity,
    show 0 ≤ L*d*r^2 by positivity]

lemma Setup.low_error (p : Setup x b c C q d L r) {A : Digraph n}
    (g : Good x b A d r) (ht : d^3 ≤ (n:ℝ)^2) (hq : q ≤ r) :
    |receiverGain A - quadraticScore x b A - columnRemainder x b A| ≤
      5*cost L * approximateError n q d r := by
  obtain ⟨h,l,hf,he,hs⟩ := proxyFits x _ d r p.hn p.reg.pos p.hd p.hr p.rle g.margins
  have ho : columnRemainder x b A = ∑ j, rem d (inSum (centeredArc x b A) j) := by
    rw [columnRemainder, ← p.hd, ite_eq_left ht]
    refine sum_congr rfl fun j _ => ?_
    have hh : |inSum (centeredArc x b A) j| ≤ d/2 := by
      apply (g.margins.cols j).trans
      nlinarith [p.hd1,p.rle]
    have hz := abs_le.mp hh
    change extendedRem d (inSum _ _) = _
    simp [extendedRem,min_eq_right hz.2,max_eq_right
      (show -d/2 ≤ inSum (centeredArc x b A) j by linarith)]
  have hp := cost_ge p.one
  have hc : 10 ≤ cost L := by linarith [p.one]
  have hd := zero_lt_one.trans_le p.hd1
  have hr := p.hr
  have hb : 10*d*r^2 ≤ cost L*approximateError n q d r := by
    have hc' : 0 < cost L := by linarith
    unfold approximateError
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ d*r^2 by positivity),
      show 0 ≤ cost L*(n*d*q^2*r^2 + d^2*r^3) by positivity]
  rw [gain_difference p.reg,ho,abs_le]
  constructor <;> linarith only [abs_le.mp (p.proxy_error g hf true hq),
    abs_le.mp (p.proxy_error g hf false hq),abs_le.mp (hs.trans hb),he]

end Dense
end ReceiverTest
