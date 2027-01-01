module

public import CliqueSubdivisions.HistogramProduct
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

open Histogram

variable {R : ℕ}

private lemma poisson_add (a b : ℝ) (k : ℕ) :
    (∑ j ∈ range (k+1), poissonAtom a j * poissonAtom b (k-j)) = poissonAtom (a+b) k := by
  unfold poissonAtom
  rw [neg_add, Real.exp_add, add_pow, mul_sum, div_eq_mul_inv _ (k.factorial:ℝ), sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hj))]
  field_simp

private lemma plus_atom {X : Type} (f : X → ℝ) (u : X → ℕ) (a b : ℝ)
    (h : ∀ j : ℕ, HasSum (fun x => if u x = j then f x else 0) (poissonAtom b j)) (k : ℕ) :
    HasSum (fun x : ℕ × X =>
      if x.1 + u x.2 = k then poissonAtom a x.1 * f x.2 else 0) (poissonAtom (a+b) k) := by
  have hs := hasSum_sum (s:=range (k+1)) fun j _ =>
    hasSum_pair (hasSum_ite_eq j (poissonAtom a j)) (h (k-j))
  rw [poisson_add] at hs
  apply hs.congr_fun
  rintro ⟨i,x⟩
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range]
  by_cases hi : i < k+1
  · simp only [hi, ite_true, show u x = k-i ↔ i + u x = k by omega, mul_ite, mul_zero]
  · simp [hi, show i + u x ≠ k by omega]

private lemma selected_atom (a : Fin R → ℝ) (q : Fin R → Prop) [DecidablePred q] (k : ℕ) :
    HasSum (fun x : Fin R → ℕ =>
      if (∑ i, if q i then x i else 0) = k then poissonVector a x else 0)
      (poissonAtom (∑ i, if q i then a i else 0) k) := by
  induction R generalizing k with
  | zero =>
    cases k <;> simp [poissonVector, poissonAtom]
  | succ R ih =>
    let b : Fin R → ℝ := fun i => a i.succ
    let r : Fin R → Prop := fun i => q i.succ
    let u (x : Fin R → ℕ) := ∑ i, if r i then x i else 0
    rw [← (Fin.consEquiv (fun _ : Fin (R+1) => ℕ)).hasSum_iff, Fin.sum_univ_succ]
    by_cases hq : q 0
    · rw [ite_eq_left hq]
      refine (plus_atom (poissonVector b) u (a 0) _ (ih b r) k).congr_fun ?_
      intro y
      simp only [Function.comp_apply, Fin.consEquiv_apply, poissonVector, Fin.sum_univ_succ,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, b, r, u, hq, ite_true]
    · rw [ite_eq_right hq, zero_add]
      have h := hasSum_pair (atom_sum (a 0)) (ih b r k)
      rw [one_mul] at h
      apply h.congr_fun
      intro y
      simp only [Function.comp_apply, Fin.consEquiv_apply, poissonVector, Fin.sum_univ_succ,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, b, r, hq, ite_false, zero_add,
        mul_ite, mul_zero]

/-- The sum over any selection of independent Poisson coordinates has a Poisson law. -/
lemma selected_tail (a : Fin R → ℝ) (q : Fin R → Prop) [DecidablePred q] (k : ℕ) :
    HasSum (fun x : Fin R → ℕ =>
      if k ≤ ∑ i, if q i then x i else 0 then poissonVector a x else 0)
      (tail (∑ i, if q i then a i else 0) k) := by
  have h := hasSum_sum (s:=range k) fun j _ => selected_atom a q j
  apply ((vector_sum a).sub h).congr_fun
  intro x
  simp only [sum_ite_eq, mem_range]
  by_cases hk : k ≤ ∑ i, if q i then x i else 0
  · simp [hk, not_lt.mpr hk]
  · simp [hk, not_le.mp hk]

end Bare
end CliqueSubdivisions
