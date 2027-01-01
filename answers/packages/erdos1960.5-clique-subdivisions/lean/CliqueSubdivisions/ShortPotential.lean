module

public import CliqueSubdivisions.ShortPotentialLoss

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

variable {Q lam τ p q : ℝ} {k h : ℕ}

lemma through_step (Q : ℝ) (d k h : ℕ) :
    potential Q d k (h+1) = potential Q d k h +
      (Q-1) * (weight k * Q^d / k) := by
  unfold potential
  push_cast
  ring

private lemma branch_factor {x y t : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    (1-1/(2*x)) * (1+t*(y+2)/(x+1)) ≤ 1+t*y/x + (2*t-1/2)/x := by
  field_simp
  linarith only [mul_nonneg ht (add_nonneg hy (by norm_num : (0:ℝ) ≤ 2))]

lemma branch_step (hq : 1 ≤ Q) (d h : ℕ) (hk : 0 < k) :
    potential Q d (k+1) (h+2) ≤ potential Q d k h +
      (2*(Q-1)-1/2) * (weight k * Q^d / k) := by
  have ht := branch_factor (Nat.cast_pos.mpr hk : (0:ℝ) < k) (Nat.cast_nonneg h)
    (sub_nonneg.mpr hq)
  have hw := weight_pos hk
  calc
    _ = weight k * Q^d * ((1-1/(2*(k:ℝ))) * (1+(Q-1)*((h:ℝ)+2)/(k+1))) := by
      unfold potential
      rw [weight_step hk]
      push_cast
      ring
    _ ≤ weight k * Q^d * (1+(Q-1)*h/k + (2*(Q-1)-1/2)/k) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by unfold potential; ring

private lemma scalar_bound (ht : 0 < τ) (ht' : τ ≤ 1/4) (hl : 0 < lam) (hl' : lam ≤ τ/8)
    (hp : lam ≤ p) (hq : 0 ≤ q) (hq' : q ≤ τ*lam/64) :
    let x := base lam τ - 1
    (1-p-q)*x + p*(2*x-1/2) + 16*q ≤ 0 := by
  intro x
  obtain ⟨he,hf⟩ := base_bounds ht ht' hl hl'
  have hx : 0 ≤ x := sub_nonneg.mpr he
  have hc : x ≤ 1/2 := by unfold x; linarith only [hf]
  have hx' : x = (1-τ)*lam/2 := by unfold x base; ring
  have hx'' : x ≤ lam/2 := by linarith only [hx',mul_pos ht hl]
  linarith only [mul_le_mul_of_nonpos_right hp (sub_nonpos.mpr hc),
    mul_nonneg hq hx,hq',mul_le_mul_of_nonneg_left hx'' hl.le,
    mul_le_mul_of_nonneg_left hl' hl.le,hx',mul_pos ht hl]

/-- Expected potential after a breadth-first step, with fresh branching probability p
and total collision probability q. -/
theorem drift (ht : 0 < τ) (ht' : τ ≤ 1/4) (hl : 0 < lam) (hl' : lam ≤ τ/8)
    (hp : lam ≤ p) (hq : 0 ≤ q) (hq' : q ≤ τ*lam/64) (hpq : p+q ≤ 1)
    (d : ℕ) (hh : h < k) :
    let Q := base lam τ
    (1-p-q) * potential Q d k (h+1) + p * potential Q d (k+1) (h+2) +
      q * collision Q d k h ≤ potential Q d k h := by
  intro Q
  have hk : 0 < k := (Nat.zero_le h).trans_lt hh
  have hQ : 1 ≤ Q := (base_bounds ht ht' hl hl').1
  have hw := weight_pos hk
  have hn : 0 ≤ weight k * Q^d / k := by positivity
  have hs := scalar_bound ht ht' hl hl' hp hq hq'
  have hb := mul_le_mul_of_nonneg_left (branch_step hQ d h hk) (hl.le.trans hp)
  have ha := mul_le_mul_of_nonneg_left (through_step Q d k h).le
    (show 0 ≤ 1-p-q by linarith only [hpq])
  rw [collision]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hs hn]

end

end CliqueSubdivisions.Short
