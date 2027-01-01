module

public import ReceiverTest.DenseHigh
public import ReceiverTest.ProxyFits

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C q d L r : ℝ} {A : Digraph n}
  {h l : Bool → Effects n}

lemma Setup.diag_corr (p : Setup x b c C q d L r) (R : Grid n)
    (hR : ∀ i, |R i i| ≤ 20*L*q*r) (i j : Fin n) : |corr R i j| ≤ 160*L*q^2*r := by
  have hl := p.Lpos
  have hq := p.qpos
  have hr := p.hr
  apply (corr_bound (by positivity) p.hn R hR i j).trans
  rw [div_le_iff₀ p.npos]
  linarith only [mul_le_mul_of_nonneg_left p.nq (show 0 ≤ L*q*r by positivity)]

lemma Setup.arc_residual (p : Setup x b c C q d L r) (w : Effects n)
    (hw : small w (10*r)) (i j : Fin n) :
    |(tiltGrid x w i j + corr (tiltGrid x w) i j) - gGrid x b w i j| ≤
      q*(400*L*q*r) := by
  have hl := p.Lpos
  have hq := p.qpos
  have hr := p.hr
  have hs : 10*r ≤ 1 := by linarith [p.rle]
  have hc (a : Fin n) : |tiltGrid x w a a| ≤ 20*L*q*r := by
    rw [tiltGrid,poissonGrad,abs_mul,abs_of_pos (p.reg.pos _)]
    apply le_trans (mul_le_mul (p.xle a)
      (Real.abs_exp_sub_one_le ((hw a a).trans hs)) (abs_nonneg _) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hw a a) (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
    exact le_of_eq (by ring)
  have h₁ := p.diag_corr _ hc i j
  have h₂ : |gGrid x b w i j - tiltGrid x w i j| ≤ L*q^2*(10*r) :=
    (p.est i j).poisson _ _ _ (hw i j) (hw j i) hs
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,(abs_nonneg _).trans h₂]

lemma Setup.lin_residual (p : Setup x b c C q d L r) (w : Effects n)
    (hw : small w (10*r)) (i j : Fin n) :
    |(linGrid x w i j + corr (linGrid x w) i j) - sGrid x b w i j| ≤
      q*(400*L*q*r) := by
  have hl := p.Lpos
  have hq := p.qpos
  have hr := p.hr
  have hs : 10*r ≤ 1 := by linarith [p.rle]
  have hc (a : Fin n) : |linGrid x w a a| ≤ 20*L*q*r := by
    rw [linGrid,abs_mul,abs_of_pos (p.reg.pos _)]
    apply le_trans (mul_le_mul (p.xle a) (hw a a) (abs_nonneg _) (by positivity))
    linarith [show 0 ≤ L*q*r by positivity]
  have h₁ := p.diag_corr _ hc i j
  have h₂ : |sGrid x b w i j - linGrid x w i j| ≤ L*q^2*(10*r) :=
    (p.est i j).score _ _ _ (hw i j) (hw j i) hs
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,(abs_nonneg _).trans h₂]

def crossGrid (x : Fin n → ℝ) (b : ℝ) (w : Effects n) : Grid n :=
  fun i j => b*x i*x j*sh w i j

lemma weighted_cross (x : Fin n → ℝ) (b : ℝ) (w : Effects n) :
    (∑ i, ∑ j, crossGrid x b w i j) = b*dot (linGrid x w) (0,x) := by
  simp only [dot, crossGrid, linGrid, sh, mul_sum, Pi.zero_apply, zero_add]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma Setup.total_cross (p : Setup x b c C q d L r) (w : Effects n) (hw : w.2 = 0) :
    dot (linGrid x w) (0,x) = dot (linGrid x w) ((fun _ => d/n),0) := by
  have hn := p.npos
  simp only [dot, sh, linGrid, hw, Pi.zero_apply, zero_add, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, ← p.hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma Setup.cross_bound (p : Setup x b c C q d L r) (g : Good x b A d r)
    (hf : ProxyFits x (centeredArc x b A) r h l) (f : Bool) :
    |∑ i, ∑ j, crossGrid x b (l f) i j| ≤ L*d^2*r^2 := by
  have hb : b ≤ L := p.reg.2.2.2.2.2.1.trans p.hC
  rw [weighted_cross,abs_mul,abs_of_pos p.reg.bpos,mul_assoc]
  apply mul_le_mul hb _ (abs_nonneg _) p.Lpos.le
  cases f
  · rw [p.total_cross _ (hf.validLin false rfl), ← hf.fitLin false _ (by exact fun _ => rfl)]
    simpa [dot, sh, total, mul_sum, mul_comm] using g.mean
  · rw [← hf.fitLin true _ (by simp [admissible])]
    have hh := g.weighted
    unfold inSum at hh
    simp only [mul_sum] at hh
    rw [sum_comm] at hh
    simpa [dot,sh,mul_comm] using hh

lemma Setup.cross_off (p : Setup x b c C q d L r) (g : Good x b A d r)
    (hf : ProxyFits x (centeredArc x b A) r h l) (f : Bool) (hq : q ≤ r) :
    |off (crossGrid x b (l f))| ≤ 11*L*d^2*r^2 := by
  have hl := p.Lpos
  have hr := p.hr
  have hn := p.npos
  have hq' := p.qpos
  have hc := p.cross_bound g hf f
  rw [mainDiagonal] at hc
  have hd (i : Fin n) : |crossGrid x b (l f) i i| ≤ L*q^2*(10*r) := by
    have hb := p.reg.bpos
    have hi := p.reg.pos i
    rw [crossGrid,abs_mul,abs_of_pos (by positivity : 0 < b*x i*x i)]
    exact mul_le_mul (p.bxle i i) (hf.boundedLin f i i) (abs_nonneg _) (by positivity)
  have hu := abs_sum_fin _ hd
  have ha : 1 ≤ n * r := p.nq.trans (mul_le_mul_of_nonneg_left hq hn.le)
  have hv : n*(L*q^2*(10*r)) ≤ 10*L*d^2*r^2 := by
    rw [p.hq]
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ L*q^2*n*r by positivity)]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hu,abs_le.mp hc,hv]

lemma Setup.cross_cell (p : Setup x b c C q d L r)
    {Z : Grid n} (hf : ProxyFits x Z r h l) (f : Bool) (hq : q ≤ r) (i j : Fin n) :
    |muSlope (x i) (x j) b (sh (h f) i j) (sh (h f) j i) -
      (crossGrid x b (l f) i j + crossGrid x b (l f) j i)| ≤ 50*L*q^2*r^2 := by
  have hl := p.Lpos
  have hr := p.hr
  have hq' := p.qpos
  have hi := p.reg.pos i
  have hj := p.reg.pos j
  have hb := p.reg.bpos
  have hu := (p.est i j).cross _ _ (10*r) (hf.bounded f i j) (hf.bounded f j i) (by
    linarith [p.rle])
  have hv : |(sh (h f) i j + sh (h f) j i) - (sh (l f) i j + sh (l f) j i)| ≤ 40*r^2 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hf.diff f i j), abs_le.mp (hf.diff f j i)]
  have hw := mul_le_mul (p.bxle i j) hv (abs_nonneg _) (by positivity)
  rw [← abs_of_pos (by positivity : 0 < b*x i*x j), ← abs_mul] at hw
  rw [abs_le]
  unfold crossGrid
  constructor <;> linarith only [abs_le.mp hu,abs_le.mp hw,
    mul_le_mul_of_nonneg_left hq (show 0 ≤ L*q^2*r by positivity)]

lemma Setup.proxy_mutual (p : Setup x b c C q d L r) (g : Good x b A d r)
    (hf : ProxyFits x (centeredArc x b A) r h l) (f : Bool) (hq : q ≤ r) :
    |deltaM x b A (h f)| ≤ d^2*(400*L*r^2) := by
  have hl := p.Lpos
  apply p.delta_bound g (hf.bounded f)
  have hv := abs_off (by positivity) _ (fun i j _ => p.cross_cell hf f hq i j)
  rw [offSub,offAdd,reverse (crossGrid x b (l f))] at hv
  rw [show (n:ℝ)^2*(50*L*q^2*r^2) = 50*L*d^2*r^2 by rw [p.hq]; ring] at hv
  rw [linearMut,abs_le]
  constructor <;> linarith only [abs_le.mp hv, abs_le.mp (p.cross_off g hf f hq),
    show 0 ≤ L*d^2*r^2 by positivity]

end Dense
end ReceiverTest
