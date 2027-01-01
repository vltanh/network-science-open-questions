module

public import ReceiverTest.DenseFit
public import ReceiverTest.CellEstimates

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C q d L r : ℝ}

lemma Estimates.large {x y B : ℝ} (e : Estimates B q x y b)
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) (hq : 0 < q) (hl : B ≤ L) :
    Estimates L q x y b := by
  constructor
  · intro u v hu hv s
    refine (e.mass u v hu hv s).trans (mul_le_mul_of_nonneg_right hl ?_)
    unfold dyadWeight tilt
    split_ifs <;> positivity
  · intro u v r hu hv hr
    exact (e.gradient u v r hu hv hr).trans (by gcongr)
  · intro u v r hu hv hr
    exact (e.muError u v r hu hv hr).trans (by gcongr)
  · intro u v r hu hv hr
    exact (e.cubic u v r hu hv hr).trans (by gcongr)
  · intro u v r hu hv hr
    have := (abs_nonneg _).trans hu
    exact (e.score u v r hu hv hr).trans (by gcongr)
  · intro u v r hu hv hr
    have := (abs_nonneg _).trans hu
    exact (e.poisson u v r hu hv hr).trans (by gcongr)
  · intro u v r hu hv hr
    have := (abs_nonneg _).trans hu
    exact (e.cross u v r hu hv hr).trans (by gcongr)
  · intro u v r hu hv hr
    have := (abs_nonneg _).trans hu
    exact (e.transport u v r hu hv hr).trans (by gcongr)

structure Setup (x : Fin n → ℝ) (b c C q d L r : ℝ) : Prop where
  reg : regular x b c C q
  hn : 4 ≤ n
  hd : d = ∑ i, x i
  hq : d = n*q
  hd1 : 1 ≤ d
  hr : 0 < r
  tiny : 5000*L^3*r ≤ 1
  one : 1 ≤ L
  hC : C ≤ L
  hCube : C^3 ≤ L
  hK : K c C ≤ L
  est : ∀ i j, Estimates L q (x i) (x j) b

lemma uniform_setup (c C : ℝ) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {n : ℕ} {x : Fin n → ℝ} {b q d r : ℝ},
      regular x b c C q → 4 ≤ n → d = ∑ i, x i → d = n*q → 1 ≤ d →
      0 < r → 5000*L^3*r ≤ 1 → Setup x b c C q d L r := by
  obtain ⟨B,hB,he⟩ := cellEstimates c C hc hC
  let L := max (max B C) (max (C^3) (K c C))
  have hl : B ≤ L := le_max_of_le_left (le_max_left _ _)
  refine ⟨L,hB.trans hl,?_⟩
  intro n x b q d r hg hn hd hq hd1 hr hs
  refine ⟨hg,hn,hd,hq,hd1,hr,hs,hB.trans hl,le_max_of_le_left (le_max_right _ _),
    le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _),?_⟩
  intro i j
  obtain ⟨_,_,hp,hu,hb,hb',hx⟩ := id hg
  exact (he q (x i) (x j) b hp hu (hx i).1 (hx i).2 (hx j).1 (hx j).2 hb hb').large
    (hg.pos i) (hg.pos j) hg.bpos hp hl

namespace Setup

variable (p : Setup x b c C q d L r)
include p

lemma Lpos : 0 < L := zero_lt_one.trans_le p.one
lemma qpos : 0 < q := p.reg.2.2.1
lemma npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from by have := p.hn; omega)
lemma qle : q ≤ L := p.reg.2.2.2.1.trans p.hC
lemma xle (i : Fin n) : x i ≤ L*q :=
  (p.reg.2.2.2.2.2.2 i).2.trans (mul_le_mul_of_nonneg_right p.hC p.qpos.le)

lemma bxle (i j : Fin n) : b*x i*x j ≤ L*q^2 := by
  have hx := p.reg.2.2.2.2.2.2
  have hb := p.reg.bpos
  have hi := p.reg.pos i
  have hj := p.reg.pos j
  have hc := zero_lt_one.trans_le p.reg.2.1
  have hq := p.qpos
  calc
    _ ≤ C*(C*q)*(C*q) := by gcongr; exact p.reg.2.2.2.2.2.1; exact (hx i).2; exact (hx j).2
    _ = C^3*q^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right p.hCube (sq_nonneg _)

lemma rle : r ≤ 1/20 := by
  have hl := one_le_pow₀ p.one (n := 3)
  nlinarith [p.hr,p.tiny]

lemma rone : r ≤ 1 := by linarith [p.rle]

lemma nq : 1 ≤ n*q := by rw [← p.hq]; exact p.hd1

end Setup

def cost (L : ℝ) := 20000000*L^5

lemma cost_ge {L : ℝ} (h : 1 ≤ L) : 1000000*L ≤ cost L := by
  have h₅ := pow_le_pow_right₀ h (show 1 ≤ 5 by decide)
  unfold cost
  linarith

lemma Setup.entropy_cost (p : Setup x b c C q d L r) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hzq : q*r ≤ L*z) :
    let α := 400*L*z*r
    let β := 400*L*r^2
    L*(2*α+q*(4*β)) ≤ 1/2 ∧ L*(4*β) ≤ 1/2 ∧
      loss L q α (4*β) ≤ cost L * (q*z^2*r^2 + q^2*r^4) := by
  intro α β
  have hl := p.one
  have hq := p.qpos
  have hr := p.hr
  have h₁ := p.Lpos
  have h₂ : 2*α + q*(4*β) ≤ 2400*L^2*z*r := by
    unfold α β
    linarith only [mul_le_mul_of_nonneg_left hzq (show 0 ≤ L*r by positivity),
      mul_le_mul_of_nonneg_left hl (show 0 ≤ L*z*r by positivity)]
  have h₃ : 4*β ≤ 1600*L^2*r := by
    unfold β
    linarith only [mul_le_mul_of_nonneg_left (p.rone.trans hl) (show 0 ≤ L*r by positivity)]
  have h₄ := p.tiny
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left h₂ h₁.le).trans
    linarith only [h₄, mul_le_mul_of_nonneg_left hz' (show 0 ≤ L^3*r by positivity)]
  · apply (mul_le_mul_of_nonneg_left h₃ h₁.le).trans
    linarith
  have hu := pow_le_pow_left₀ (show 0 ≤ 2*α + q*(4*β) by unfold α β; positivity) h₂ 2
  have hv := pow_le_pow_right₀ hl (show 3 ≤ 5 by decide)
  have hw : 0 ≤ L^5 * q*z^2*r^2 := by positivity
  have hlq : 0 ≤ L^5*q^2*r^4 := by positivity
  unfold loss cost
  unfold β at hu ⊢
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ L*q by positivity),
    mul_le_mul_of_nonneg_right hv (show 0 ≤ q^2*r^4 by positivity),hw,hlq]

lemma Setup.profile_error (p : Setup x b c C q d L r) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hzq : q*r ≤ L*z)
    (A : Digraph n) {f : Bool} {R : Grid n} {h : Effects n} (ha : admissible f h)
    (hh : small h 1) (hm : arcMatch (centeredArc x b A) R f)
    (hg : ∀ i j, i ≠ j → |R i j - gGrid x b h i j| ≤ q*(400*L*z*r))
    (he : |deltaM x b A h| ≤ d^2*(400*L*r^2)) :
    |2*(profile A f - shift x b A h 0)| ≤ cost L * (n*d*z^2*r^2 + d^2*r^4) := by
  have hp := p.Lpos
  obtain ⟨hs,ht,hl⟩ := p.entropy_cost hz hz' hzq
  rw [p.hq, mul_pow] at he
  apply le_trans (profile_bound p.reg p.hn p.one p.est A ha hh hm hg (by positivity) he hs ht)
  apply le_trans (mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ)))
  rw [p.hq]
  exact le_of_eq (by ring)

end Dense
end ReceiverTest
