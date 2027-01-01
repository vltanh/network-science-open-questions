module

public import ReceiverTest.DenseSetup

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C q d L r : ℝ} {A : Digraph n}

lemma Setup.delta_bound (p : Setup x b c C q d L r) (g : Good x b A d r)
    {h : Effects n} (hh : small h (10*r)) (hm : |linearMut x b h| ≤ 300*L*d^2*r^2) :
    |deltaM x b A h| ≤ d^2*(400*L*r^2) := by
  have hl := p.Lpos
  have hq := p.qpos
  have hh' : 10*r ≤ 1 := by linarith [p.rle]
  have e := abs_off (n := n) (a := L*q^2*(10*r)^2) (by positivity)
    (fun i j => muGrad (x i) (x j) b (sh h i j) (sh h j i) -
      muSlope (x i) (x j) b (sh h i j) (sh h j i))
    (fun i j _ => (p.est i j).muError _ _ _ (hh i j) (hh j i) hh')
  simp only [muGrad,offSub] at e
  have h₁ : |deltaM x b A h - (mutualCount A - expectedMut x b) + linearMut x b h| ≤
      50*L*d^2*r^2 := by
    unfold deltaM expectedMut linearMut mGrid
    rw [p.hq, abs_le]
    constructor <;> linarith only [abs_le.mp e]
  have hv := g.pairs
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp hv,abs_le.mp hm,
    mul_le_mul_of_nonneg_right p.one (show 0 ≤ d^2*r^2 by positivity)]

lemma third_swap (x y b u v : ℝ) : third y x b v u = third x y b u v := by
  simp only [third, State, Fintype.sum_prod_type, Fintype.sum_bool, dyadWeight,
    Bool.false_eq_true, ↓reduceIte]
  ring

def thirdGrid (x : Fin n → ℝ) (b : ℝ) (w : Effects n) : Grid n :=
  fun i j => third (x i) (x j) b (sh w i j) (sh w j i)

lemma third_sum (x : Fin n → ℝ) (b : ℝ) (w : Effects n) :
    off (thirdGrid x b w)/2 = cubic x b w := by
  rw [← pair_sum, sum_div]
  refine sum_congr rfl fun e _ => ?_
  simp only [thirdGrid]
  rw [third_swap (x e.val.1) (x e.val.2), add_self_div_two]
  rfl

lemma Setup.cubic_error (p : Setup x b c C q d L r) (A : Digraph n)
    {w : Effects n} (hw : small w r) :
    |2*(shift x b A w 0 - base x b A) - quadraticLog x b A w.1 w.2 + cubic x b w/3|
      ≤ L*n*d*r^4 := by
  have hl := p.Lpos
  have hq := p.qpos
  have hh := abs_off (n := n) (a := L*q*r^4) (by positivity)
    (fun i j => 2*logGrid x b w i j - quadGrid x b w i j - thirdGrid x b w i j/3)
    (fun i j _ => (p.est i j).cubic _ _ _ (hw i j) (hw j i) p.rone)
  rw [offSub,offSub,off_div,off_mul] at hh
  rw [shift_base p.reg.pos p.reg.bpos,quad_form,← third_sum,p.hq,abs_le]
  constructor <;> linarith only [abs_le.mp hh, (abs_nonneg _).trans hh]

def difference (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) (f : Bool) :=
  2*(profile A f - base x b A) - qMax x b A f

lemma gain_difference (hr : regular x b c C q) (A : Digraph n) :
    receiverGain A - quadraticScore x b A =
      difference x b A true - difference x b A false := by
  rw [gain_eq_profile, score_eq hr]
  unfold difference
  ring

lemma Setup.high_fit (p : Setup x b c C q d L r) (g : Good x b A d r)
    (hh : (n:ℝ)^2 < d^3) (f : Bool) :
    |difference x b A f| ≤
      2*cost L*(n*d*r^4 + d^2*r^4) + Real.sqrt n/Real.log n := by
  obtain ⟨w,ha,he,hw,hm,hc⟩ := g.fit hh f
  have hl := p.Lpos
  have hq := p.qpos
  have hr := p.hr
  have hd := p.hd1
  have hv : 0 ≤ d := zero_le_one.trans hd
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hmg := p.delta_bound g (h := w) (fun i j => (hw i j).trans (by linarith))
    (hm.trans (by
      linarith only [mul_le_mul_of_nonneg_right p.one (show 0 ≤ d^2*r^2 by positivity),
        show 0 ≤ d^2*r^2 by positivity]))
  have hg (i j : Fin n) (_ : i ≠ j) :
      |sGrid x b w i j - gGrid x b w i j| ≤ q*(400*L*r*r) := by
    rw [abs_sub_comm]
    apply ((p.est i j).gradient _ _ _ (hw i j) (hw j i) p.rone).trans
    linarith [show 0 ≤ L*q*r^2 by positivity]
  have hu := p.profile_error hr.le p.rone (mul_le_mul_of_nonneg_right p.qle hr.le)
    A ha (fun i j => (hw i j).trans p.rone) (exact_match p.reg A he) hg hmg
  have hK : L ≤ cost L := by linarith [cost_ge p.one]
  have hn' := mul_le_mul_of_nonneg_right hK (show 0 ≤ n*d*r^4 by positivity)
  have hd' : 0 ≤ cost L*d^2*r^4 := by have := hl.trans_le hK; positivity
  rw [difference,qMax_eq p.reg A ha he, abs_le]
  have hb := p.cubic_error A hw
  constructor <;> linarith only [abs_le.mp hb,abs_le.mp hu,abs_le.mp hc,
    (abs_nonneg _).trans hc,hn',hd']

lemma Setup.high_error (p : Setup x b c C q d L r) (g : Good x b A d r)
    (hh : (n:ℝ)^2 < d^3) :
    |receiverGain A - quadraticScore x b A - columnRemainder x b A| ≤
      4*cost L*(n*d*r^4 + d^2*r^4) + 2*(Real.sqrt n/Real.log n) := by
  rw [gain_difference p.reg, columnRemainder, ← p.hd, ite_eq_right hh.not_ge, sub_zero]
  apply le_trans (abs_sub _ _)
  linarith only [p.high_fit g hh true,p.high_fit g hh false]

end Dense
end ReceiverTest
