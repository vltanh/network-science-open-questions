module

public import CliqueSubdivisions.ForestStirling
public import CliqueSubdivisions.ForestEGF
public import CliqueSubdivisions.ForestExterior

/-! Separate the common exponential factor, the renewal probability,
the Poisson probability of the core size and the normalized exterior coefficient. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity

variable {n m s : ℕ} {w x y c : ℝ}

def normalizer (n : ℕ) (w : ℝ) := exp (-(n.choose 2:ℝ)*log (1+w))

lemma independent_eq (hw : 0 < w) (S : EdgeSet n) :
    independent (w/(1+w)) S = normalizer n w * w^S.card := by
  have hs : S.card ≤ n.choose 2 := by simpa using card_le_univ S
  rw [independent,normalizer,neg_mul,exp_neg,exp_natCast_mul,exp_log (by positivity),
    show 1-w/(1+w) = (1+w)⁻¹ by field_simp;ring,div_pow,div_eq_mul_inv,inv_pow]
  rw [mul_assoc,← mul_inv,← pow_add,Nat.add_sub_of_le hs,mul_comm]

lemma normalizer_upper (hw : 0 < w) (hc : (n:ℝ)*w ≤ 2) :
    normalizer n w ≤ exp (3 - (n:ℝ)*(n*w)/2) := by
  have hl : w-w^2 ≤ log (1+w) := by
    have hh := log_le_sub_one_of_pos (show 0 < (1+w)⁻¹ by positivity)
    rw [log_inv] at hh
    have h : (1+w)⁻¹ ≤ 1-w+w^2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith only [show 0 ≤ w^3 by positivity]
    linarith only [hh,h]
  rw [normalizer, exp_le_exp]
  have he := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (n.choose 2))
  rw [Nat.cast_choose_two] at he ⊢
  linarith only [he,hc,pow_le_pow_left₀ (show 0 ≤ n*w by positivity) hc 2,
    show 0 ≤ n*w^2 by positivity]

/-- Mean of the Poisson factor for the core size. -/
def rate (w x y h : ℝ) := y/w * tilt x h

/-- Exponent in units of the inverse edge odds. -/
def action (c x y h : ℝ) :=
  c*log (c/y) - c - c^2/2 + c*y + y - y^2/2 - x^2/2 + y*tilt x h

def common (n m : ℕ) (w x y h : ℝ) :=
  normalizer n w * n.factorial / arg w y ^ n *
    (6 * exp (-m) * exp (pure w y) * exp (rate w x y h))

lemma common_nonneg (n m : ℕ) (hw : 0 < w) (x : ℝ) (hy : 0 < y) (h : ℝ) :
    0 ≤ common n m w x y h := by unfold common normalizer arg; positivity

lemma action_exp (hw : 0 < w) (hy : 0 < y) (hn : 0 < n)
    (hc : c = n*w) (hx : x^2 = 2*m*w) (h : ℝ) :
    exp (action c x y h / w) =
      (n:ℝ)^n / arg w y ^ n * exp (-n) * exp (-(n:ℝ)*c/2) *
        exp (-m) * exp (pure w y) * exp (rate w x y h) := by
  have hlog : log (c/y)+y = log (n / arg w y) := by
    apply exp_injective
    rw [exp_add,exp_log (show 0 < c/y by rw [hc];positivity),
      exp_log (show 0 < (n:ℝ)/arg w y by unfold arg; positivity),arg,exp_neg,hc]
    field_simp
  have he : action c x y h / w = n*log (n / arg w y) + (-(n:ℝ)) +
      (-(n:ℝ)*c/2) + (-m:ℝ) + pure w y + rate w x y h := by
    rw [← hlog, action,pure,rate,hx,hc]
    field_simp
    ring
  rw [he,exp_add,exp_add,exp_add,exp_add,exp_add,exp_natCast_mul,
    exp_log (show 0 < (n:ℝ)/arg w y by unfold arg; positivity),div_pow]

lemma common_upper (hw : 0 < w) (hy : 0 < y) (hn : 0 < n)
    (hc : c = n*w) (hc' : c ≤ 2) (hx : x^2 = 2*m*w) (h : ℝ) :
    common n m w x y h ≤
      18*exp 3*√n * exp (action c x y h / w) := by
  have hz : 0 < arg w y := by unfold arg; positivity
  have hu := normalizer_upper hw (hc.ge.trans hc')
  rw [← hc,sub_eq_add_neg,exp_add,← neg_div,← neg_mul] at hu
  rw [common,action_exp hw hy hn hc hx h]
  calc
    _ ≤ exp 3 * exp (-(n:ℝ)*c/2) *
        (3*√n*(n:ℝ)^n * exp (-n)) / arg w y ^ n *
        (6 * exp (-m) * exp (pure w y) * exp (rate w x y h)) := by
      have : 0 ≤ normalizer n w := (exp_pos _).le
      gcongr
      exact factorial_upper hn
    _ = _ := by ring

lemma weight_identity (hw : 0 < w) (hy : 0 < y) (hs : s ≤ n)
    (m : ℕ) (x h : ℝ) :
    (n.choose s:ℝ) * (normalizer n w *
      (6*exp (-m)*tilt x h ^ s*renewal (2*m+1) s (2*m) (x*exp h) *
        rootedWeight s (n-s) w)) =
    common n m w x y h * renewal (2*m+1) s (2*m) (x*exp h) *
      poissonAtom (rate w x y h) s *
      (rootedWeight s (n-s) w * arg w y ^ (n-s) / (n-s).factorial *
        exp (-(s:ℝ)*y - pure w y)) := by
  have hz : 0 < arg w y := by unfold arg; positivity
  have hp : exp (pure w y) * exp (-(s:ℝ)*y - pure w y) = exp (-y)^s := by
    rw [← exp_add,← exp_natCast_mul]
    congr 1
    ring
  have ha : rate w x y h * exp (-y) = arg w y * tilt x h := by
    unfold rate arg
    ring
  rw [common,Nat.cast_choose ℝ hs,poissonAtom,show arg w y ^ n =
    arg w y ^ s * arg w y ^ (n-s) by rw [← pow_add,Nat.add_sub_of_le hs]]
  rw [show exp (-(s:ℝ)*y - pure w y) = exp (-y)^s / exp (pure w y) from
    (eq_div_iff (exp_pos _).ne').mpr ((mul_comm _ _).trans hp),
    exp_neg (rate w x y h)]
  field_simp
  rw [mul_assoc _ _ (exp (-y)^s),← mul_pow,ha,mul_pow]
  ring

end

end CliqueSubdivisions.Forest
