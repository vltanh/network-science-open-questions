module

public import StrictExchange.Contacts

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

def arc (y : Plan V k) (u v : Board V k) :=
  bit (R.link u v) * (bit (y u = y v) - bit (home u = home v))

def loss (y : Plan V k) : ℤ :=
  ∑ v : V, ∑ w : V, bit (R.H.Adj v w) * bit (y (inl (R.root,v)) ≠ y (inl (R.root,w)))

theorem arc_sym (y : Plan V k) (u v : Board V k) : R.arc y u v = R.arc y v u := by
  have adj : R.link u v ↔ R.link v u :=
    ⟨fun e => (show R.graph.Adj u v from e).symm, fun e => (show R.graph.Adj v u from e).symm⟩
  unfold arc
  rw [adj, bit_swap (y u), bit_swap (home u)]

theorem arc_sum (y : Plan V k) :
    cost R.graph home - cost R.graph y = ∑ u, ∑ v, R.arc y u v := by
  simp only [cost, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  change bit (R.link u v) * _ - bit (R.link u v) * _ = _
  rw [bit_ne, bit_ne, arc]
  ring

theorem arc_players (y : Plan V k) :
    (∑ u, ∑ v, R.arc y (inl u) (inl v)) = -R.loss y := by
  rw [Fintype.sum_prod_type, sum_eq_single R.root]
  · unfold loss
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type, sum_eq_single R.root]
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun w _ => ?_
      simp [arc, link, bit_ne]
      ring
    · intro i _ hi
      simp [arc, link, hi, bit]
    · simp
  · intro i _ hi
    simp [arc, link, hi, bit]
  · simp

theorem arc_anchors (y : Plan V k) :
    (∑ a, ∑ b, R.arc y (inr a) (inr b)) = -anchorLoss y := by
  unfold anchorLoss
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single a.1]
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← anchor_only (y := y) a t]
    simp [arc, link, bit_ne]
    ring
  · intro i _ hi
    simp [arc, link, Ne.symm hi, bit]
  · simp

/-- The mover graph and anchor cliques start with no cut edges.
    Only the incidences can save cost. See `lem:split`. -/
theorem split_gain (y : Plan V k) :
    cost R.graph home - cost R.graph y =
      2 * R.saving y - R.loss y - anchorLoss y := by
  rw [R.arc_sum]
  simp only [Fintype.sum_sum_type, sum_add_distrib]
  have cross : ∑ a, ∑ u, R.arc y (inr a) (inl u) = R.saving y := by
    rw [sum_comm]
    simp_rw [R.arc_sym y (inr _) (inl _)]
    rfl
  rw [R.arc_anchors, R.arc_players, cross]
  have e : ∑ u, ∑ a, R.arc y (inl u) (inr a) = R.saving y := rfl
  rw [e]
  ring

end Design

end StrictExchange
end
