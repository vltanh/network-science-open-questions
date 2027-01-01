module

public import CliqueSubdivisions.CyclicResidual
public import CliqueSubdivisions.Forest

@[expose] public section

namespace CliqueSubdivisions.Cyclic

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real Simplicity Forest

variable {n m s b t : ℕ} {w x y z : ℝ}

def multiplier (s b t : ℕ) (w y : ℝ) :=
  ((b.choose t:ℝ) * exterior s b t w) * arg w y ^ b / b.factorial *
    exp (-(s:ℝ)*y - pure w y)

/-- Counting every parent map gives a Poisson atom in place of the rooted tree factor. -/
lemma mark_factor (hw : 0 < w) (hy : 0 < y) (ht : t ≤ b) (s : ℕ) :
    multiplier s b t w y =
      poissonAtom (((s:ℝ)+t)*y) t *
        (freeTerm w (arg w y) (b-t)*exp (-pure w y)) := by
  have hp : 0 < arg w y := by unfold arg;positivity
  rw [multiplier,Nat.cast_choose ℝ ht,exterior,freeTerm,poissonAtom,
    show arg w y ^ b = arg w y ^ t * arg w y ^ (b-t)
      by rw [← pow_add,Nat.add_sub_of_le ht]]
  have h : exp (-(((s:ℝ)+t)*y)) = exp (-(s:ℝ)*y) * exp (-y)^t := by
    rw [← exp_natCast_mul,← exp_add]
    congr 1
    ring
  rw [h,sub_eq_add_neg,exp_add,mul_pow]
  unfold arg
  rw [div_pow,mul_pow]
  field_simp

lemma free_le (hw : 0 < w) (hy : 0 < y) (hy' : y ≤ 1) (b : ℕ) :
    freeTerm w (arg w y) b * exp (-pure w y) ≤ 1 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  exact (single_le_sum (f := freeTerm w (arg w y))
    (fun _ _ => freeTerm_nonneg hw.le (by unfold arg;positivity) _)
    (show b ∈ range (b+1) by simp)).trans (series_bound hw hy.le hy' _)

/-- Normalize a layer with prescribed core size and number of attached vertices. -/
lemma mass_identity (hw : 0 < w) (hy : 0 < y) (hs : s ≤ n)
    (m t : ℕ) (x : ℝ) :
    (n.choose s:ℝ) * ((↑((n-s).choose t):ℝ) * layer n m w x s t) =
    common n m w x y 0 * renewal (2*m+1) s (2*m) (x*exp 0) *
      poissonAtom (rate w x y 0) s * multiplier s (n-s) t w y := by
  have hz : 0 < arg w y := by unfold arg; positivity
  have hp : exp (pure w y) * exp (-(s:ℝ)*y - pure w y) = exp (-y)^s := by
    rw [← exp_add,← exp_natCast_mul]
    congr 1
    ring
  have ha : rate w x y 0 * exp (-y) = arg w y * tilt x 0 := by
    unfold rate arg
    ring
  rw [layer,multiplier,common,Nat.cast_choose ℝ hs,poissonAtom,show arg w y ^ n =
    arg w y ^ s * arg w y ^ (n-s) by rw [← pow_add,Nat.add_sub_of_le hs]]
  rw [show exp (-(s:ℝ)*y - pure w y) = exp (-y)^s / exp (pure w y) from
    (eq_div_iff (exp_pos _).ne').mpr ((mul_comm _ _).trans hp),
    exp_neg (rate w x y 0)]
  field_simp
  rw [mul_assoc _ _ (exp (-y)^s),← mul_pow,ha,mul_pow]
  ring

lemma central_common (hn : 0 < n) (hw : 0 < w) (hz : Small z)
    (hc : parameter z = n*w) (hx : Central z x) (hxx : x^2 = 2*m*w) :
    common n m w x (rootMean z x) 0 ≤ 18*exp 3*n := by
  have ha := action_near hz (central_lower hz hx)
    (show x ≤ 3 by linarith only [hx.2,hz.small])
  have hh := common_upper hw (root_pos hz x) hn hc hz.two hxx 0
  have he : exp (action (parameter z) x (rootMean z x) 0 / w) ≤ 1 := by
    apply exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (ha.trans (neg_nonpos.mpr
      (div_nonneg (mul_nonneg hz.pos.le (sq_nonneg _)) (by norm_num)))) hw.le
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact hh.trans ((mul_le_of_le_one_right (by positivity) he).trans
    (mul_le_mul_of_nonneg_left ((sqrt_le_left (by positivity)).mpr
      (by rw [sq];exact le_mul_of_one_le_left (by positivity) ht)) (by positivity)))

lemma layer_control (hn : 0 < n) (hw : 0 < w) (hz : Small z)
    (hc : parameter z = n*w) (hx : Central z x) (hxx : x^2 = 2*m*w)
    (hs : s ≤ n) (ht : t ≤ n-s) :
    (n.choose s:ℝ) * ((↑((n-s).choose t):ℝ) * layer n m w x s t) ≤
      18*exp 3*n * poissonAtom (((s:ℝ)+t)*rootMean z x) t := by
  let y := rootMean z x
  have hy : 0 < y := root_pos hz x
  have hy' : y ≤ 1 := root_upper hz (central_lower hz hx)
  have hx' : 0 ≤ x := by linarith only [hx.1,hz.pos]
  have hrr : 0 ≤ rate w x y 0 := mul_nonneg (by positivity) (tilt_nonneg hx' 0)
  have hr : renewal (2*m+1) s (2*m) (x*exp 0) ≤ 1 :=
    (single_le_sum (f := fun s => renewal (2*m+1) s (2*m) (x*exp 0))
      (fun _ _ => renewal_nonneg (by positivity) _ _ _) (show s ∈ range (s+1) by simp)).trans
      (renewal_sum (by positivity) _ _ _)
  have hp := common_nonneg n m hw x hy 0
  have hq := renewal_nonneg (show 0 ≤ x*exp 0 by positivity) (2*m+1) s (2*m)
  have hm := Histogram.atom_nonneg (show 0 ≤ ((s:ℝ)+t)*y by positivity) t
  rw [mass_identity hw hy hs,mark_factor hw hy ht]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hm (free_le hw hy hy' _))
    (mul_nonneg (mul_nonneg hp hq) (Histogram.atom_nonneg hrr _))).trans
    (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg hp hq)
      (atom_one hrr s)).trans ((mul_le_of_le_one_right hp hr).trans
        (central_common hn hw hz hc hx hxx))) hm)

end

end CliqueSubdivisions.Cyclic
