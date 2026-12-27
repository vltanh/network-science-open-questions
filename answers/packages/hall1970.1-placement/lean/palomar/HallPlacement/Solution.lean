module

public import HallPlacement.Placement

public section

open Finset HallPlacement

namespace HallPlacementChallenge

variable {V K : Type} [Fintype V] [Fintype K]

theorem overlap {P Q : Array2 V} (hp : Projection P) (hq : Projection Q)
    (π : Equiv.Perm V) : pair P (relabel Q π) ≤ min (tr P) (tr Q) := by
  exact HallPlacement.overlap hp hq π

theorem dual_bound {D : V → V → V → V → ℝ} {u v : V → V → V → ℝ} {r s : V → ℝ}
    (cert : Dual D u v r s) (π : Equiv.Perm V) :
    (∑ a, ∑ x, D a (π a) x (π x)) ≤ (∑ a, r a) + ∑ b, s b := by
  exact HallPlacement.dual_bound cert π

theorem priced_certificate {P Q : K → Array2 V} {w t : K → ℝ}
    (hp : ∀ k, Projection (P k)) (hq : ∀ k, Projection (Q k))
    (ht : ∀ k, t k ≤ w k)
    {u v : V → V → V → ℝ} {r s : V → ℝ}
    {A : Array2 V} (h : V → ℝ) (ha : ∀ x, ∑ a, A a x = 0)
    (cert : Dual (fun a b x y => entries t P Q a b x y + A a x * h y) u v r s)
    (π : Equiv.Perm V) :
    ceilingSum t P Q - ((∑ a, r a) + ∑ b, s b) ≤ ceilingSum w P Q - score w P Q π := by
  exact HallPlacement.priced_certificate hp hq ht h ha cert π

theorem certificate {P Q : K → Array2 V} {w t : K → ℝ}
    (hp : ∀ k, Projection (P k)) (hq : ∀ k, Projection (Q k))
    (ht : ∀ k, t k ≤ w k)
    {u v : V → V → V → ℝ} {r s : V → ℝ}
    (cert : Dual (entries t P Q) u v r s) (π : Equiv.Perm V) :
    ceilingSum t P Q - ((∑ a, r a) + ∑ b, s b) ≤ ceilingSum w P Q - score w P Q π := by
  exact HallPlacement.certificate hp hq ht cert π

theorem energy {C L : Array2 V} (G : Array2 V) (π : Equiv.Perm V)
    (off : ∀ a x, a ≠ x → C a x = -L a x)
    (row : ∀ a, ∑ x, L a x = 0) (col : ∀ x, ∑ a, L a x = 0) :
    twiceCost C G π = 2 * pair L (relabel G π) := by
  exact HallPlacement.energy G π off row col

omit [Fintype V] in
theorem product_expansion {I T : Type} [Fintype I] [Fintype T]
    (P : I → Array2 V) (Q : T → Array2 V) (α : I → ℝ) (β : T → ℝ)
    (a b x y : V) :
    entries (fun k : I × T => α k.1 * β k.2) (fun k => P k.1) (fun k => Q k.2)
      a b x y = (∑ i, α i * P i a x) * ∑ j, β j * Q j b y := by
  exact HallPlacement.product_expansion P Q α β a b x y

theorem placement_bound {P Q : K → Array2 V} {w t : K → ℝ} {L G J : Array2 V}
    {c : ℝ} (π : Equiv.Perm V)
    (hp : ∀ k, Projection (P k)) (hq : ∀ k, Projection (Q k))
    (ht : ∀ k, t k ≤ w k)
    (hj : ∀ a x, J (π a) (π x) = J a x)
    (he : ∀ a b x y, entries w P Q a b x y = (c * J a x - L a x) * G b y)
    {u v : V → V → V → ℝ} {r s : V → ℝ}
    (cert : Dual (entries t P Q) u v r s) :
    c * pair J G - ceilingSum w P Q + ceilingSum t P Q -
      ((∑ a, r a) + ∑ b, s b) ≤ pair L (relabel G π) := by
  exact HallPlacement.placement_bound π hp hq ht hj he cert

end HallPlacementChallenge
