module

public import HallPlacement.Projection

@[expose] public section
namespace HallPlacement
open Finset

variable {V K : Type} [Fintype V] [Fintype K]

/-- A row assignment and its outer assignment share the image of the marked vertex. -/
structure Dual (D : V → V → V → V → ℝ) (u v : V → V → V → ℝ) (r s : V → ℝ) : Prop where
  inner : ∀ a b x y, (x = a ↔ y = b) → D a b x y ≤ u a b x + v a b y
  outer : ∀ a b, (∑ x, u a b x) + (∑ y, v a b y) ≤ r a + s b

theorem dual_bound {D : V → V → V → V → ℝ} {u v : V → V → V → ℝ} {r s : V → ℝ}
    (cert : Dual D u v r s) (π : Equiv.Perm V) :
    (∑ a, ∑ x, D a (π a) x (π x)) ≤ (∑ a, r a) + ∑ b, s b := by
  rw [← Equiv.sum_comp π s, ← sum_add_distrib]
  refine sum_le_sum fun a _ => le_trans ?_ (cert.outer a (π a))
  rw [← Equiv.sum_comp π (v a (π a)), ← sum_add_distrib]
  exact sum_le_sum fun x _ => cert.inner a (π a) x (π x) π.injective.eq_iff.symm

def entries (t : K → ℝ) (P Q : K → Array2 V) (a b x y : V) : ℝ :=
  ∑ k, t k * (P k a x * Q k b y)

def score (w : K → ℝ) (P Q : K → Array2 V) (π : Equiv.Perm V) : ℝ :=
  ∑ k, w k * pair (P k) (relabel (Q k) π)

def ceilingSum (w : K → ℝ) (P Q : K → Array2 V) : ℝ :=
  ∑ k, w k * min (tr (P k)) (tr (Q k))

theorem cells (w : K → ℝ) (P Q : K → Array2 V) (π : Equiv.Perm V) :
    score w P Q π = ∑ a, ∑ x, entries w P Q a (π a) x (π x) := by
  simp only [score, pair, relabel, entries, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Every retained weight supplies a valid correction to the spectral bound. -/
theorem priced_certificate {P Q : K → Array2 V} {w t : K → ℝ}
    (hp : ∀ k, Projection (P k)) (hq : ∀ k, Projection (Q k))
    (ht : ∀ k, t k ≤ w k)
    {u v : V → V → V → ℝ} {r s : V → ℝ}
    {A : Array2 V} (h : V → ℝ) (ha : ∀ x, ∑ a, A a x = 0)
    (cert : Dual (fun a b x y => entries t P Q a b x y + A a x * h y) u v r s)
    (π : Equiv.Perm V) :
    ceilingSum t P Q - ((∑ a, r a) + ∑ b, s b) ≤ ceilingSum w P Q - score w P Q π := by
  have h : score t P Q π ≤ (∑ a, r a) + ∑ b, s b := by
    rw [cells]
    have hz : (∑ a, ∑ x, A a x * h (π x)) = 0 := by
      rw [sum_comm]
      simp only [← sum_mul, ha, zero_mul, sum_const_zero]
    have d := dual_bound cert π
    simp only [sum_add_distrib, hz, add_zero] at d
    exact d
  refine le_trans (sub_le_sub_left h (ceilingSum t P Q)) ?_
  unfold score ceilingSum
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_right (ht k) (sub_nonneg.mpr (overlap (hp k) (hq k) π))

theorem certificate {P Q : K → Array2 V} {w t : K → ℝ}
    (hp : ∀ k, Projection (P k)) (hq : ∀ k, Projection (Q k))
    (ht : ∀ k, t k ≤ w k)
    {u v : V → V → V → ℝ} {r s : V → ℝ}
    (cert : Dual (entries t P Q) u v r s) (π : Equiv.Perm V) :
    ceilingSum t P Q - ((∑ a, r a) + ∑ b, s b) ≤ ceilingSum w P Q - score w P Q π := by
  apply priced_certificate hp hq ht (A := fun _ _ => 0) (fun _ => 0) (by simp)
    (u := u) (v := v) _ π
  simpa using cert

end HallPlacement
