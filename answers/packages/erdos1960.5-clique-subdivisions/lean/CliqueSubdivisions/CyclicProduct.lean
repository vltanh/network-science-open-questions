module

public import CliqueSubdivisions.CyclicCode
public import CliqueSubdivisions.Forest

@[expose] public section

namespace CliqueSubdivisions.Cyclic

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity Forest

variable {n t : ℕ} {w z ε : ℝ}

/-- Successive factors for a marked tree after summing over its vertex set. -/
def product (n : ℕ) (w : ℝ) (t : ℕ) :=
  ((n-1).descFactorial t:ℝ) * w^t *
    exp ((t:ℝ) + (((n-t).choose 2:ℝ) - (n.choose 2:ℝ))*log (1+w))

lemma product_nonneg (hw : 0 ≤ w) (n t : ℕ) : 0 ≤ product n w t := by
  unfold product
  positivity

lemma product_zero (n : ℕ) (w : ℝ) : product n w 0 = 1 := by simp [product]

lemma product_succ (ht : t+1 ≤ n) (w : ℝ) :
    product n w (t+1) = product n w t * (((n-1-t:ℕ):ℝ)*w *
      exp (1-((n-1-t:ℕ):ℝ)*log (1+w))) := by
  have h : (n-t).choose 2 = (n-1-t) + (n-(t+1)).choose 2 := by
    rw [show n-t = (n-(t+1)).succ by omega,Nat.choose_succ_succ,Nat.choose_one_right,
      show n-1-t = n-(t+1) by omega]
  rw [product,product,h,Nat.descFactorial_succ,pow_succ]
  push_cast
  rw [show (t:ℝ)+1+(((n-(t+1)).choose 2:ℝ) - (n.choose 2:ℝ))*log (1+w) =
    ((t:ℝ)+(((n-1-t:ℕ):ℝ)+(↑((n-(t+1)).choose 2):ℝ) - (n.choose 2:ℝ))*log (1+w)) +
      (1-((n-1-t:ℕ):ℝ)*log (1+w)) by ring,exp_add]
  ring

def markedMass (n : ℕ) (w : ℝ) (t : ℕ) :=
  ((n-1).choose t:ℝ) * (normalizer n w * (((t:ℝ)+1)^t*w^t*(1+w)^((n-t).choose 2)))

lemma marked_identity (hw : 0 < w) (n t : ℕ) :
    markedMass n w t = exp 1 * poissonAtom ((t:ℝ)+1) t * product n w t := by
  rw [markedMass,product,Nat.descFactorial_eq_factorial_mul_choose,poissonAtom,normalizer]
  rw [exp_add,sub_mul,sub_eq_add_neg,exp_add,exp_natCast_mul,exp_log (by positivity)]
  rw [show -((t:ℝ)+1) = -1 + -(t:ℝ) by ring,exp_add,exp_neg 1,exp_neg (t:ℝ),neg_mul]
  push_cast
  field_simp

lemma log_lower (hw : 0 < w) : w-w^2 ≤ log (1+w) := by
  have hh := log_le_sub_one_of_pos (show 0 < (1+w)⁻¹ by positivity)
  rw [log_inv] at hh
  have h : (1+w)⁻¹ ≤ 1-w+w^2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [show 0 ≤ w^3 by positivity]
  linarith only [hh,h]

lemma log_gap (hz : 0 < z) {l : ℝ} (h : 1+z/4 ≤ l) (h' : l ≤ 2) :
    log l ≤ l-1-z^2/128 := by
  have hx : 0 ≤ l-1 := by linarith only [h,hz]
  have hh := log_upper hx
  rw [show 1+(l-1) = l by ring] at hh
  have hc : (l-1)^3 ≤ (l-1)^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [h'])
  linarith only [hh,hc,pow_le_pow_left₀ (by positivity : 0 ≤ z/4)
    (show z/4 ≤ l-1 by linarith only [h]) 2,sq_nonneg z]

lemma factor_bound (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    (hε : ε ≤ 1) (he : 32 ≤ ε*(n*z)) (ht : t+1 < n) :
    ((n-1-t:ℕ):ℝ)*w * exp (1-((n-1-t:ℕ):ℝ)*log (1+w)) ≤
      exp (2*w - (min ((t:ℝ)+1) (ε*(n*z)/16) - min (t:ℝ) (ε*(n*z)/16))*z^2/128) := by
  let m := ((n-1-t:ℕ):ℝ)
  have hm : 0 < m := by unfold m;exact_mod_cast (show 0 < n-1-t by omega)
  have he' : m = n-(t:ℝ)-1 := by
    unfold m
    rw [Nat.cast_sub (by omega : t ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    ring
  have hm' : m*w ≤ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hw.le) (hc ▸ hz.two)
    rw [he']
    linarith only [Nat.cast_nonneg (α := ℝ) t]
  have hg : m*w - 2*w ≤ m * log (1+w) := by
    linarith only [mul_le_mul_of_nonneg_left (log_lower hw) hm.le,
      mul_le_mul_of_nonneg_right hm' hw.le]
  change m*w*exp (1-m*log (1+w)) ≤ _
  rw [← exp_log (show 0 < m*w by positivity),← exp_add,exp_le_exp]
  by_cases ht' : (t:ℝ) < ε*(n*z)/16
  · have hze := hz.pos
    have ht'' : (t:ℝ)+1 ≤ n*z/8 := by
      linarith only [he,ht',mul_le_of_le_one_left (show 0 ≤ n*z by positivity) hε]
    have hlow : 1+z/4 ≤ m*w := by
      rw [he']
      linarith only [hc,hz.lower,mul_le_mul_of_nonneg_right ht'' hw.le,
        mul_le_mul_of_nonneg_right hz.two hze.le,congrArg (· * z) hc]
    have hdiff : min ((t:ℝ)+1) (ε*(n*z)/16) - min (t:ℝ) (ε*(n*z)/16) ≤ 1 := by
      rw [min_eq_left ht'.le]
      linarith only [min_le_left ((t:ℝ)+1) (ε*(n*z)/16)]
    linarith only [hg,log_gap hze hlow hm',mul_le_mul_of_nonneg_right hdiff (sq_nonneg z)]
  have ht'' : ε*(n*z)/16 ≤ t := le_of_not_gt ht'
  rw [min_eq_right ht'',min_eq_right (by linarith only [ht''] : ε*(n*z)/16 ≤ (t:ℝ)+1)]
  linarith only [hg,log_le_sub_one_of_pos (mul_pos hm hw)]

lemma product_bound (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    (hε : ε ≤ 1) (he : 32 ≤ ε*(n*z)) (ht : t < n) :
    product n w t ≤ exp (2*(t:ℝ)*w - min (t:ℝ) (ε*(n*z)/16)*z^2/128) := by
  induction t with
  | zero =>
    rw [product_zero,Nat.cast_zero,min_eq_left (by linarith only [he] : 0 ≤ ε*(n*z)/16)]
    simp
  | succ t ih =>
    rw [product_succ ht.le,Nat.cast_succ]
    refine (mul_le_mul (ih (by omega)) (factor_bound hz hw hc hε he ht)
      (by positivity) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring

lemma marked_bound (hz : Small z) (hw : 0 < w) (hc : parameter z = n*w)
    (hε : ε ≤ 1) (he : 32 ≤ ε*(n*z)) (ht : t < n) (ht' : ε*(n*z) < (t:ℝ)+1) :
    markedMass n w t ≤ exp 5 * exp (-(ε/2048)*(n*z^3)) := by
  rw [marked_identity hw]
  have h := product_bound hz hw hc hε he ht
  rw [min_eq_right (by linarith only [he,ht'] : ε*(n*z)/16 ≤ t)] at h
  refine (mul_le_mul (mul_le_of_le_one_right (exp_pos _).le
    (atom_one (by positivity) t)) h (product_nonneg hw.le _ _) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.le) hw.le,hc,hz.two]

end

end CliqueSubdivisions.Cyclic
