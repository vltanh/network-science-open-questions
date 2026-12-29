module

public import DyadProfile.Geometry

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace DyadProfile


/-- The single-observation affinity is one minus half the squared root distance. See `lem:affinity`. -/
theorem affinity {S : Type} [Fintype S] (p q : S → ℝ) (hp : Law p) (hq : Law q) :
    ∑ a, √(p a) * √(q a) = 1 - gap p q / 2 := by
  have h : gap p q = 2 - 2 * ∑ a, √(p a) * √(q a) := by
    calc
      _ = ∑ a, (p a + q a - 2 * (√(p a) * √(q a))) := by
        exact sum_congr rfl fun a _ => by nlinarith [sq_sqrt (hp.1 a), sq_sqrt (hq.1 a)]
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hp.2, hq.2]; ring
  linarith

private theorem mp {I S : Type} [Fintype I] (p : I → S → ℝ) [Fintype S]
    (hp : ∀ i, Law (p i)) (x : I → S) : 0 ≤ mass p x :=
  prod_nonneg fun i _ => (hp i).1 _

private theorem compareAtom (p q t : ℝ) (hp : 0 ≤ p) (h : p * exp (2*t) ≤ q) :
    p ≤ exp (-t) * (√p * √q) := by
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hp, ← exp_half, show 2*t/2 = t by ring] at hh
  rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos t)]
  have h1 := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg p)
  rwa [← mul_assoc, Real.mul_self_sqrt hp, mul_comm p] at h1

/-- A likelihood comparison under independent observations has an affinity bound. See `thm:test`. -/
theorem competition {I S : Type} [Fintype I] [Fintype S]
    (p q : I → S → ℝ) (t : ℝ)
    (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i)) :
    (∑ x : I → S with mass p x * exp (2*t) ≤ mass q x, mass p x) ≤
      exp (-t - (∑ i, gap (p i) (q i)) / 2) := by
  have h1 : (∑ x : I → S with mass p x * exp (2*t) ≤ mass q x, mass p x) ≤
      exp (-t) * ∑ x : I → S, √(mass p x) * √(mass q x) := by
    rw [sum_filter, mul_sum]
    refine sum_le_sum fun x _ => ?_
    split
    · exact compareAtom _ _ _ (mp p hp x) (by assumption)
    · positivity
  have h2 : ∑ x : I → S, √(mass p x) * √(mass q x) =
      ∏ i, ∑ a, √(p i a) * √(q i a) := by
    rw [Fintype.prod_sum (κ := fun _ : I => S)]
    refine sum_congr rfl fun x _ => ?_
    unfold mass
    rw [Real.sqrt_prod _ (fun i _ => (hp i).1 _),
        Real.sqrt_prod _ (fun i _ => (hq i).1 _), prod_mul_distrib]
  rw [h2] at h1
  refine h1.trans ?_
  rw [sub_eq_add_neg, exp_add, div_eq_mul_inv, sum_mul, ← sum_neg_distrib, Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine Finset.prod_le_prod₀ ?_ ?_
  · exact fun _ _ => sum_nonneg fun _ _ => by positivity
  · intro i _
    rw [affinity _ _ (hp i) (hq i)]
    rw [← div_eq_mul_inv]
    linarith [Real.add_one_le_exp (-(gap (p i) (q i) / 2))]

/-- Simultaneous comparison over a finite set of fitted tables. See `thm:family`. -/
theorem family {I S M : Type} [Fintype I] [Fintype S]
    (p : I → S → ℝ) (q : M → I → S → ℝ) (A : Finset M) (t d : ℝ)
    (hp : ∀ i, Law (p i)) (hq : ∀ m ∈ A, ∀ i, Law (q m i))
    (hd : ∀ m ∈ A, d ≤ ∑ i, gap (p i) (q m i)) :
    (∑ x : I → S with ∃ m ∈ A, mass p x * exp (2*t) ≤ mass (q m) x, mass p x) ≤
      A.card * exp (-t - d / 2) := by
  let E (x : I → S) (m : M) := mass p x * exp (2*t) ≤ mass (q m) x
  let W (x : I → S) (m : M) := if E x m then mass p x else 0
  have h0 (x : I → S) (m : M) : 0 ≤ W x m := by
    unfold W
    split
    · exact mp p hp x
    · exact le_rfl
  calc
    _ ≤ ∑ x : I → S, ∑ m ∈ A, W x m := by
      rw [sum_filter]
      refine sum_le_sum fun x _ => ?_
      split
      · rename_i h
        obtain ⟨m,hm,ht⟩ := h
        calc
          _ = W x m := (ite_eq_left ht).symm
          _ ≤ _ := single_le_sum (fun m _ => h0 x m) hm
      · exact sum_nonneg fun m _ => h0 x m
    _ ≤ ∑ _m ∈ A, exp (-t - d/2) := by
      rw [sum_comm]
      refine sum_le_sum fun m hm => ?_
      have hx := competition p (q m) t hp (hq m hm)
      rw [sum_filter] at hx
      exact hx.trans (Real.exp_le_exp.mpr (by linarith [hd m hm]))
    _ = _ := by simp

end DyadProfile
