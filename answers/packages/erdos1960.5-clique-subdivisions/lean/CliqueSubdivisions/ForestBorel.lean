module

public import CliqueSubdivisions.ForestBranching
public import Mathlib.Data.Nat.Choose.Cast

/-! Exponential tilting of the rooted forest counts gives the total
progeny distribution with Poisson offspring, indexed by the nonroot vertices. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {w y : ℝ}

/-- Normalized coefficient for t additional vertices reached from a roots. -/
def borel (a t : ℕ) (y : ℝ) :=
  attached a t * (y * Real.exp (-y))^t / t.factorial * Real.exp (-(a:ℝ)*y)

lemma borel_nonneg (hy : 0 ≤ y) (a t : ℕ) : 0 ≤ borel a t y :=
  mul_nonneg (div_nonneg (mul_nonneg (attached_nonneg _ _) (by positivity)) (by positivity))
    (Real.exp_pos _).le

lemma borel_atom {a : ℕ} (ha : 0 < a) (t : ℕ) (y : ℝ) :
    borel a t y = a / ((a:ℝ)+t) * poissonAtom (((a:ℝ)+t)*y) t := by
  have h : 0 < (a:ℝ)+t := by positivity
  unfold borel poissonAtom
  rw [mul_pow,← Real.exp_natCast_mul, mul_pow]
  rw [show -(((a:ℝ)+t)*y) = t*(-y)+-(a:ℝ)*y by ring, Real.exp_add]
  field_simp
  linear_combination y^t * attached_mul a t

lemma borel_step (a t : ℕ) (y : ℝ) :
    borel (a+1) t y = ∑ j ∈ range (t+1), poissonAtom y j * borel (a+j) (t-j) y := by
  unfold borel
  rw [← attached_add,sum_mul,div_eq_mul_inv,sum_mul,sum_mul]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ t := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : Real.exp (-((↑(a+j) : ℝ))*y) = Real.exp (-(a:ℝ)*y) * Real.exp (-y)^j := by
    rw [← Real.exp_natCast_mul,← Real.exp_add]
    push_cast
    ring_nf
  rw [he,Nat.cast_choose ℝ h, Nat.cast_one,one_pow,
    show (y * Real.exp (-y))^t =
      (y * Real.exp (-y))^j * (y * Real.exp (-y))^(t-j) by rw [← pow_add,Nat.add_sub_of_le h],
    mul_pow]
  unfold poissonAtom
  rw [show -(↑(a+1):ℝ)*y = -y+-(a:ℝ)*y by push_cast;ring,Real.exp_add]
  field_simp

lemma borel_sum (hy : 0 ≤ y) (a n : ℕ) :
    (∑ t ∈ range (n+1), borel a t y) ≤ 1 := by
  suffices h : ∀ N a n, a+n=N → (∑ t ∈ range (n+1), borel a t y) ≤ 1 from h _ _ _ rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rintro (_ | a) n hn
    · rw [sum_eq_single_of_mem 0 (by simp)]
      · simp [borel]
      intro t _ ht
      simp [borel,attached,ht]
    simp_rw [borel_step]
    rw [sum_range_diag_flip (n+1) (fun j t => poissonAtom y j * borel (a+j) t y)]
    calc
      _ ≤ ∑ j ∈ range (n+1), poissonAtom y j := by
        apply sum_le_sum
        intro j hj
        have h := mem_range.mp hj
        rw [← mul_sum,show n+1-j = n-j+1 by omega]
        exact mul_le_of_le_one_right (Histogram.atom_nonneg hy _)
          (ih (a+n) (by omega) _ _ (by omega))
      _ ≤ _ := by
        rw [← (Histogram.atom_sum y).tsum_eq]
        exact (Histogram.atom_sum y).summable.sum_le_tsum _ (fun _ _ => Histogram.atom_nonneg hy _)

def arg (w y : ℝ) := y * Real.exp (-y) / w

def freeTerm (w z : ℝ) (b : ℕ) := freeWeight w b 0 * z^b / b.factorial

lemma freeTerm_nonneg (hw : 0 ≤ w) {z : ℝ} (hz : 0 ≤ z) (b : ℕ) :
    0 ≤ freeTerm w z b :=
  div_nonneg (mul_nonneg (free_nonneg hw _ _) (by positivity)) (by positivity)

lemma normalized (hw : 0 < w) (a b : ℕ) (y : ℝ) :
    expansion a b w * arg w y ^ b / b.factorial =
      Real.exp ((a:ℝ)*y) *
        ∑ t ∈ range (b+1), borel a t y * freeTerm w (arg w y) (b-t) := by
  rw [expansion,div_eq_mul_inv,sum_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro t ht
  have h : t ≤ b := Nat.le_of_lt_succ (mem_range.mp ht)
  rw [Nat.cast_choose ℝ h,borel,freeTerm,
    show arg w y ^ b = arg w y ^ t * arg w y ^ (b-t) by rw [← pow_add,Nat.add_sub_of_le h],
    neg_mul,Real.exp_neg ((a:ℝ)*y)]
  unfold arg
  rw [div_pow]
  field_simp

lemma normalized_free (hw : 0 < w) (a b : ℕ) (y : ℝ) :
    freeWeight w (a+b) a * arg w y ^ b / b.factorial =
      Real.exp ((a:ℝ)*y) *
        ∑ t ∈ range (b+1), borel a t y * freeTerm w (arg w y) (b-t) := by
  rw [free_expansion, normalized hw]

lemma normalized_rooted (hw : 0 < w) (s b : ℕ) (y : ℝ) :
    rootedWeight s b w * arg w y ^ b / b.factorial =
      Real.exp ((s:ℝ)*y) *
        ∑ t ∈ range (b+1), borel s t y * freeTerm w (arg w y) (b-t) := by
  rw [rooted_expansion, normalized hw]

end

end CliqueSubdivisions.Forest
