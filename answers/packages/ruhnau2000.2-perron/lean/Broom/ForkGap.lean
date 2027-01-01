module

public import Broom.Fork

@[expose] public section
open Finset
noncomputable section

namespace Broom

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {o a b : V} {w : V → ℝ} {x : ℝ}

lemma Peak.neighborBound (E : Peak G o x w) (h : G.Adj a b) : w b ≤ x*w a := by
  have z := single_le_sum (f := w) (fun i _ => (E.pos i).le)
    ((G.mem_neighborFinset a b).mpr h)
  rwa [E.equation] at z

lemma Peak.stepBound (E : Peak G o x w) (hx : x ≤ 2501/1000) (h : G.Adj a b) :
    399/1000 * w a ≤ w b := by
  linarith only [E.neighborBound h.symm, mul_le_mul_of_nonneg_right hx (E.pos b).le, E.pos b]

private lemma rayNear {q : ℝ} (hq : 0 < q) (hu : q < 1)
    (hx : |q+1/q - 5/2| < 1/1000) : 49/100 ≤ q ∧ q ≤ 51/100 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  constructor
  · by_contra! ht
    have a := rayOrder hq ht.le (by norm_num)
    linarith
  · by_contra! ht
    have a := rayOrder (show (0:ℝ) < 51/100 by norm_num) ht.le hu
    linarith

private lemma forkEstimate {q y z H c : ℝ}
    (hx : |x - 5/2| < 1/1000) (qr : 49/100 ≤ q ∧ q ≤ 51/100)
    (hy : 0 < y) (hz : 0 < z) (p : z ≤ 1703/1000 * y)
    (m : 1798/1000 * y ≤ H) (hc : c ≤ 77/100) :
    (x-2) * (y/16) < (x-2)*H + y - z - c*(y - q*z) := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  have d : 0 ≤ y - q*z := by
    linarith only [mul_le_mul_of_nonneg_right qr.2 hz.le, p, hy]
  have t : 0 ≤ H := le_trans (by positivity) m
  linarith only [mul_le_mul_of_nonneg_right hc d,
    mul_le_mul_of_nonneg_right qr.1 hz.le,
    mul_le_mul_of_nonneg_right lo.le t, mul_le_mul_of_nonneg_right hi.le hy.le,
    p, m, hy]

/-- A branch at the endpoint of a broom prefix forces a positive mass gap. See `lem:fork`. -/
theorem firstForkGap {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (L : Finset V) (p : ℕ → V) (i : ℕ) (F : FirstFork G o L p i)
    (hx : |x - 5/2| < 1/1000) : 4 + w (p i)/16 < ∑ v, w v := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  have h2 : 2 < x := by linarith
  have up : x ≤ 2501/1000 := by linarith
  obtain ⟨q,hq,hu,ex⟩ := rayParameter h2
  have qr := rayNear hq hu (by rwa [← ex])
  obtain ⟨a,b,hab,ha,hb,hfree,ea,eb⟩ := F.fork
  obtain ⟨s,t,_⟩ := F.toBroomPrefix.forkBounds E hab ha hb hfree ea eb
  have ya := E.stepBound up ea
  have yb := E.stepBound up eb
  have z : w (p (i-1)) ≤ 1703/1000 * w (p i) := by
    linarith only [s, ya, yb, mul_le_mul_of_nonneg_right up (E.pos (p i)).le]
  have m : 1798/1000 * w (p i) ≤ prefixMass w L p i := by linarith only [t, ya, yb]
  have c : (x-1)*q^(i-1) ≤ 77/100 := by
    have h := F.len
    have b := pow_le_pow_of_le_one hq.le hu.le (show 1 ≤ i-1 by omega)
    rw [pow_one] at b
    exact (mul_le_mul (by linarith : x-1 ≤ 1501/1000) (b.trans qr.2)
      (by positivity) (by norm_num)).trans (by norm_num)
  have u := forkEstimate hx qr (E.pos _) (E.pos _) z m c
  obtain ⟨d,e⟩ := F.toBroomPrefix.conservation E hq hu ex
  rw [d, ← mul_assoc (x-1)] at e
  have g : 0 ≤ (2*q-1)^2/(q*(1-q)) := by
    have := sub_pos.mpr hu
    positivity
  have gap : w (p i)/16 < (∑ v, w v) - (4 + (2*q-1)^2/(q*(1-q))) := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr h2)).mp
    rwa [e]
  linarith only [g,gap]

end Broom
