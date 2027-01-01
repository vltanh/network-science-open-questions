module

public import Broom.Paths

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace Broom
namespace Fork

lemma terminalIdentity {x q : ℝ} (hq : 0 < q) (hx : x = q + 1/q)
    (v : ℕ → ℝ) (h : v 0 = 1) (i : ℕ) (hi : 1 ≤ i)
    (step : ∀ j, j+2 ≤ i → v j + v (j+2) = x*v (j+1)) :
    (1-q^2)*(v i-q^i) = (1-(q^i)^2)*(v i-q*v (i-1)) := by
  have hq' : q*x = q^2+1 := by rw [hx]; field_simp
  induction i, hi using Nat.le_induction with
  | base => simp [h]
  | succ j hj ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    specialize ih (fun u hu => step u (by omega))
    have id : v (j+1)-q*v j = q*(v (j+2)-q*v (j+1)) := by
      linear_combination -q * step j le_rfl - v (j+1) * hq'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih ⊢
    rw [id] at ih
    rw [pow_succ q (j+1)]
    linear_combination q * ih

lemma rootRelation {x q : ℝ} (hq : 0 < q) (hx : x = q + 1/q) :
    x-5/x-q = (1-2*q) * (1+2*q) / (q*(1+q^2)) := by
  rw [hx]
  field_simp
  ring

lemma forkSide {x q y z : ℝ} (hq : 0 < q) (hu : q < 1) (hx : x = q + 1/q)
    (hy : 0 < y) (hz : z + 2*y/x ≤ x*y) (i : ℕ)
    (hd : x-5/x-q = q^(i-1)*(y-q*z)) :
    q < 1/2 ∧ 5/2 < x ∧ 0 < y-q*z ∧ 1-2*q ≤ x-5/x-q := by
  have xq : x*q = q^2+1 := by rw [hx]; field_simp
  have xp : 0 < x := by rw [hx]; positivity
  have d : 0 < y-q*z := by
    rw [← le_sub_iff_add_le] at hz
    have t := mul_le_mul_of_nonneg_left hz hq.le
    have a : 0 < 1-q^2 := by nlinarith
    have b : 0 < y-q*(x*y-2*y/x) := by
      apply (mul_pos_iff_of_pos_left xp).mp
      have e : x*(y-q*(x*y-2*y/x)) = q*y*(1-q^2) := by
        field_simp
        linear_combination -(x+q)*xq
      rw [e]
      positivity
    linarith
  have pos : 0 < x-5/x-q := by rw [hd]; positivity
  have p : 0 < q*(1+q^2) := by positivity
  rw [rootRelation hq hx, lt_div_iff₀ p] at pos
  have h : q < 1/2 := by nlinarith
  have high : 5/2 < x := by
    apply (mul_lt_mul_iff_left₀ hq).mp
    rw [xq]
    nlinarith
  refine ⟨h,high,d,?_⟩
  rw [rootRelation hq hx, le_div_iff₀ p]
  have q3 : q^2 ≤ 1 := by nlinarith
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)

lemma forkWeight {x q y z : ℝ} {i : ℕ} (hq : 0 < q) (hx : x = q + 1/q)
    (hz : z + 2*y/x = x*y)
    (terminal : (1-q^2)*(y-q^i) = (1-(q^i)^2)*(y-q*z)) (hu : q < 1) :
    y = (1+q^2)*q^i / (1+q^2*(q^i)^2) := by
  have xq : x*q = q^2+1 := by rw [hx]; field_simp
  have xp : 0 < x := by rw [hx]; positivity
  have d : (1+q^2)*(y-q*z) = q^2*(1-q^2)*y := by
    field_simp at hz
    linear_combination -q^2*hz + (q*z-q^2*y-x*q*y-y)*xq
  have pos : 0 < 1-q^2 := by nlinarith
  apply (eq_div_iff (by positivity)).mpr
  apply (mul_left_cancel₀ pos.ne')
  linear_combination (1+q^2)*terminal + (1-(q^i)^2)*d

lemma binaryBound {i : ℕ} (hi : 12 ≤ i) :
    (i:ℝ) * (1/2:ℝ)^(i-1) ≤ 1/100 := by
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have a : (12:ℝ) ≤ j := by exact_mod_cast hj
    have b : (0:ℝ) ≤ (1/2:ℝ)^(j-1) := by positivity
    rw [Nat.cast_succ, show j+1-1 = j-1+1 by omega, pow_succ]
    nlinarith

lemma weightFloor {q y z : ℝ} {i : ℕ} (hi : 12 ≤ i) (hq : 0 < q) (hu : q < 1/2)
    (hb : y ≤ 1) (hz : 0 < z) (hd : 0 < y-q*z)
    (hl : 1-2*q ≤ q^(i-1)*(y-q*z))
    (te : (1-q^2)*(y-q^i) = (1-(q^i)^2)*(y-q*z)) :
    99/100 ≤ 2^i*y := by
  have t : q^i ≤ y := by
    have d : 0 < 1-q^2 := by nlinarith
    have p : q^i ≤ 1 := pow_le_one₀ hq.le (by linarith)
    have p' : 0 ≤ q^i := by positivity
    have z' : 0 ≤ 1-(q^i)^2 := by nlinarith
    have l := mul_nonneg z' hd.le
    rw [← te] at l
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left d).mp l)
  have low : 1-2*q ≤ (1/2:ℝ)^(i-1) :=
    hl.trans ((mul_le_of_le_one_right (by positivity) (by nlinarith)).trans
      (pow_le_pow_left₀ hq.le hu.le _))
  have small := (mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ i by positivity)).trans (binaryBound hi)
  have p := one_add_mul_le_pow (show (-2:ℝ) ≤ 2*q-1 by linarith) i
  rw [show (1:ℝ)+(2*q-1) = 2*q by ring, mul_pow] at p
  linarith [mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2^i)]

lemma penaltyFloor {x q S y z W u : ℝ} {i : ℕ}
    (hi : 12 ≤ i) (hp : 0 < q) (hu : q < 1/2)
    (hx : 5/2 < x) (he : x < 2501/1000) (hy : 0 < y) (hz : 0 < z)
    (ha : z + u ≤ x*y) (hb : y + u ≤ W)
    (eq : (x-2) * (S - (4 + (2*q-1)^2/(q*(1-q)))) =
      (x-2) * W + y - z - (x-1)*(q^(i-1)*(y-q*z))) :
    (798/1000*y ≤ u → 3/8*y < S-4) ∧ (869/1000*y ≤ u → 9/16*y < S-4) := by
  have qsmall : q^(i-1) ≤ 1/2048 := by
    have h := pow_le_pow_left₀ hp.le hu.le (i-1)
    apply h.trans
    have a := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num) (show 11 ≤ i-1 by omega)
    norm_num at a
    exact a
  have d : q^(i-1)*(y-q*z) ≤ 1/2048*y := by
    apply (mul_le_mul_of_nonneg_left (show y-q*z ≤ y by nlinarith)
      (pow_nonneg hp.le _)).trans
    exact mul_le_mul_of_nonneg_right qsmall hy.le
  have loss : (x-1)*(q^(i-1)*(y-q*z)) ≤ 1/1000*y := by
    have a := mul_le_mul_of_nonneg_left d (show 0 ≤ x-1 by linarith)
    nlinarith
  have p : 0 < x-2 := by linarith
  have g : 0 < 1-q := by linarith
  have v : 0 ≤ (x-2)*((2*q-1)^2/(q*(1-q))) := by positivity
  have H : (x-1)*u - y - y/1000 ≤ (x-2)*(S-4) := by
    linarith [mul_le_mul_of_nonneg_left hb p.le]
  constructor <;> intro a <;> apply (mul_lt_mul_iff_right₀ p).mp <;>
    nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ x-1 by linarith)]

lemma driftUpper {x q : ℝ} (hq : 0 < q) (hu : q < 1/2) (hx : x = q + 1/q) :
    (2*q-1)^2/(q*(1-q)) ≤ x-5/x-q := by
  rw [rootRelation hq hx, div_le_div_iff₀ (by exact mul_pos hq (by linarith)) (by positivity)]
  have t : (1-2*q)*(1+q^2) ≤ (1+2*q)*(1-q) := by nlinarith [pow_pos hq 3]
  linarith [mul_le_mul_of_nonneg_left t (mul_nonneg hq.le (show 0 ≤ 1-2*q by linarith))]

lemma costWindow {x q S y z : ℝ} {i : ℕ} (hq : 0 < q) (hu : q < 1/2)
    (hx : x = q + 1/q) (hx' : 5/2 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : x-5/x-q = q^(i-1)*(y-q*z)) (he : z+2*y/x = x*y)
    (eq : (x-2) * (S - (4 + (2*q-1)^2/(q*(1-q)))) =
      (x-2) * (y+2*y/x) + y - z - (x-1)*(x-5/x-q)) :
    y/x - 3*(1/2:ℝ)^(i-1)*y ≤ S-4 ∧ S-4 < y/x := by
  have triv : 0 < x-2 := by linarith
  have dp : 0 < x-5/x-q := by
    rw [rootRelation hq hx]
    have t : 0 < 1-2*q := by linarith
    positivity
  have xdiv : x*(y/x) = y := by field_simp
  have f : 2*y/x = 2*(y/x) := by ring
  have main : (x-2)*(S-4-y/x) =
      (x-2)*((2*q-1)^2/(q*(1-q))) - (x-1)*(x-5/x-q) := by
    rw [f] at eq he
    linarith
  constructor
  · have d : x-5/x-q ≤ (1/2:ℝ)^(i-1)*y := by
      rw [hd]
      exact (mul_le_mul_of_nonneg_left (show y-q*z ≤ y by nlinarith) (pow_nonneg hq.le _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hu.le _) hy.le)
    have k := mul_le_mul_of_nonneg_left d triv.le
    have p : 0 < 1-q := by linarith
    have a : 0 ≤ (x-2)*((2*q-1)^2/(q*(1-q))) := by positivity
    apply (mul_le_mul_iff_right₀ triv).mp
    linarith [mul_pos (show 0 < 2*x-5 by linarith) dp]
  · apply (mul_lt_mul_iff_right₀ triv).mp
    linarith [mul_le_mul_of_nonneg_left (driftUpper hq hu hx) triv.le]

lemma scaledCost {x q S y : ℝ} {i : ℕ}
    (hq : 0 < q) (hu : q < 1/2) (hx : x = q + 1/q)
    (he : y = (1+q^2)*q^i / (1+q^2*(q^i)^2))
    (hlo : 1-2*q ≤ (1/2:ℝ)^(i-1))
    (h : y/x - 3*(1/2:ℝ)^(i-1)*y ≤ S-4 ∧ S-4 < y/x) :
    1/2 - (i+6:ℝ)*(1/2:ℝ)^(i-1) ≤ 2^i*(S-4) ∧ 2^i*(S-4) < 1/2 := by
  have hi : 0 < (2:ℝ)^i := by positivity
  have xp : 5/2 < x := by
    rw [hx]
    field_simp
    nlinarith
  have yn : 0 < y := by rw [he]; positivity
  have b : 2^i * q^i ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by linarith)
  have qb : (1+q^2)*q^i ≤ 5/4*q^i := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have yh : y ≤ 5/4*q^i := by
    rw [he]
    exact (div_le_self (by positivity) (by nlinarith [show 0 ≤ q^2*(q^i)^2 by positivity])).trans qb
  have yu : 2^i*y ≤ 5/4 := by linarith [mul_le_mul_of_nonneg_left yh hi.le]
  have u : 2^i*(y/x) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith
  refine ⟨?_,(mul_lt_mul_of_pos_left h.2 hi).trans_le u⟩
  have b' := one_add_mul_le_pow (show (-2:ℝ) ≤ 2*q-1 by linarith) (i+1)
  rw [show (1:ℝ)+(2*q-1) = 2*q by ring, mul_pow, Nat.cast_add, Nat.cast_one] at b'
  have eq : 2^i*(y/x) * (1+q^2*(q^i)^2) = 2^(i+1)*q^(i+1)/2 := by
    rw [he,hx,pow_succ,pow_succ]
    field_simp
    ring
  have qp : q^2*(q^i)^2 ≤ (1/2:ℝ)^(i-1) := by
    have m : q^2 ≤ 1 := by nlinarith
    have p : q^i ≤ 1 := pow_le_one₀ hq.le (by linarith)
    have a : q^i ≤ (1/2:ℝ)^(i-1) :=
      (pow_le_pow_left₀ hq.le hu.le i).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    exact (mul_le_of_le_one_left (sq_nonneg _) m).trans
      ((pow_le_of_le_one (by positivity) p (by decide : (2:ℕ) ≠ 0)).trans a)
  have low : 1 - (i+1:ℝ)*(1/2:ℝ)^(i-1) ≤ 2^(i+1)*q^(i+1) := by
    linarith [mul_le_mul_of_nonneg_left hlo (show (0:ℝ) ≤ i+1 by positivity)]
  have t := mul_le_mul u qp (by positivity) (by norm_num)
  have v := mul_le_mul_of_nonneg_left yu (show 0 ≤ (1/2:ℝ)^(i-1) by positivity)
  linarith [mul_le_mul_of_nonneg_left h.1 hi.le, show (0:ℝ) ≤ (1/2:ℝ)^(i-1) by positivity]

end Fork
end Broom
