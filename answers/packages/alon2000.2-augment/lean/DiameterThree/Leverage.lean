module

public import DiameterThree.Axes

@[expose] public section
open Finset Matrix
open scoped Classical
noncomputable section

namespace DiameterThree.Compress

variable {V : Type} [Fintype V]

variable {A U : Kernel V} {d : ℝ} {x : V → ℝ}

def DiscreteEntries (A : Kernel V) : Prop := ∀ i j, A i j = 0 ∨ 1 ≤ A i j

lemma square_range (h : Flat A d) (hz : DiscreteEntries A) (i : V) :
    d ≤ (A*A) i i ∧ (A*A) i i ≤ d + surplus (ball A d) i := by
  have a := h.two hz i i
  have b := h.three hz i i
  have c : ball A d i i - 1 ≤ surplus (ball A d) i :=
    (le_max_left _ _).trans (single_le_sum (f := fun j => max (ball A d i j-1) 0)
      (fun _ _ => le_max_right _ _) (mem_univ i))
  conv_lhs at c => simp only [ball,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq]
  refine ⟨?_,by linarith only [b,c,h.pos i i]⟩
  rcases hz i i with t|t <;> nlinarith

private lemma entry_le (h : Flat A d) (hz : DiscreteEntries A) (hd : 0 ≤ d)
    (i : V) (hi : surplus (ball A d) i ≤ d) (j : V) :
    A i j ≤ 2 * Real.sqrt d := by
  have a := (square_range h hz i).2
  have b := atEdge h.pos h.pos i j i
  have c : A j i = A i j := congrArg (fun N : Kernel V => N i j) h.sym
  rw [c] at b
  nlinarith only [a,b,hi,Real.sq_sqrt hd,Real.sqrt_nonneg d,hd,h.pos i j]

private lemma fourth (h : Flat A d) (hz : DiscreteEntries A) (hd : 0 ≤ d)
    (i : V) (hi : surplus (ball A d) i ≤ d) :
    (A*(A*(A*A))) i i ≤ 2*d*(A*A) i i + d + 4*d*Real.sqrt d := by
  have hb : (A * ball A d) i i ≤ d + 2*Real.sqrt d*surplus (ball A d) i := by
    rw [Matrix.mul_apply,show d + 2*Real.sqrt d*surplus (ball A d) i =
      (∑ j, A i j) + 2*Real.sqrt d*(∑ j, max (ball A d i j-1) 0) from by rw [h.row_i];rfl,
      Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have e : ball A d j i = ball A d i j := congrArg (fun N : Kernel V => N i j) h.sym_ball
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left (le_max_left (ball A d i j-1) 0) (h.pos i j),
      mul_le_mul_of_nonneg_right (entry_le h hz hd i hi j)
        (le_max_right (ball A d i j-1) 0)]
  conv_lhs at hb => simp only [ball,mul_add,mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linarith only [hb,h.pos.mul (h.pos.mul h.pos) i i,h.pos.mul h.pos i i,h.pos i i,
    mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg d),
    mul_le_mul_of_nonneg_left (entry_le h hz hd i hi i) hd]


private lemma estimate {t z : ℝ} (ht : 2 ≤ t)
    (hb : (2*t^2-1)^2*z ≤ 2*(t^2)^2 + t^2 + 4*t^2*t) :
    z ≤ 1/2 + 10/t := by
  have hp : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (2*t^2-1)^2 by
    have : 0 < 2*t^2-1 := by nlinarith
    positivity)
  apply hb.trans
  field_simp
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le ht
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- The inner eigenvectors occupy at most about half a good coordinate. -/
lemma leverage (f : Axes A U x) (h : Flat A d) (hz : DiscreteEntries A) (hd : 4 ≤ d)
    (i : V) (hi : surplus (ball A d) i ≤ d) :
    (∑ k ∈ univ.filter (fun k => |x k| ≤ 1), (U i k)^2) ≤ 1/2 + 10/Real.sqrt d := by
  have h0 : 0 ≤ d := by linarith
  have hs := Real.sq_sqrt h0
  have ht : 2 ≤ Real.sqrt d := by nlinarith [Real.sqrt_nonneg d]
  apply estimate ht
  rw [hs]
  let y := fun k => ((2*d-x k^2)^2)*(U i k)^2
  have a : (2*d-1)^2 * (∑ k ∈ univ.filter (fun k => |x k| ≤ 1), (U i k)^2) ≤ ∑ k, y k := by
    rw [Finset.mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun k => |x k| ≤ 1) univ)
      (f := y) (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have u := (mem_filter.mp hk).2
    have q : x k ^ 2 ≤ 1 := by nlinarith [sq_abs (x k),abs_nonneg (x k)]
    nlinarith
  have b : (∑ k, y k) = 4*d^2 - 4*d*(A*A) i i + (A*(A*(A*A))) i i := by
    obtain ⟨b,c⟩ := f.powers h.sym i
    conv_rhs => lhs; lhs; rw [← mul_one (4*d^2),← f.norm i]
    rw [← b,← c,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by unfold y;ring
  linarith only [a,b,fourth h hz h0 i hi,mul_le_mul_of_nonneg_left (square_range h hz i).1 h0]

end DiameterThree.Compress
