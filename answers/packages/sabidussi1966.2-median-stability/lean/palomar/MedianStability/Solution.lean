module

public import MedianStability.Witnesses

public section

open SimpleGraph MedianStability

namespace MedianStabilityChallenge

variable {V : Type*} {G H : SimpleGraph V} {x z w : V}

/-- Sabidussi's admissibility inequality implies contraction at the recipient. -/
theorem switch_improves (hc : G.Connected) (hxz : x ≠ z) (hw : G.dist x w ≤ G.dist x z) :
    Improves G (switch G x z w) x := by
  exact MedianStability.switch_improves hc hxz hw

/-- A single insertion from a batch realizes the worst comparison against y pointwise. -/
theorem single_edge (hc : G.Connected) (sub : G ≤ H) (h : Improves G H x) (y : V) :
    ∃ z, edge x z ≤ H ∧ ∀ v,
      ((G ⊔ edge x z).dist y v : ℤ) - (G ⊔ edge x z).dist x v ≤
        (H.dist y v : ℤ) - H.dist x v := by
  exact MedianStability.single_edge hc sub h y

variable [Fintype V]

/-- Testing one insertion at a time characterizes safety for all batches. -/
theorem all_insertions_iff (hc : G.Connected) (x : V) :
    (∀ H : SimpleGraph V, G ≤ H → Improves G H x → Median H x) ↔
      ∀ z, Median (G ⊔ edge x z) x := by
  exact MedianStability.all_insertions_iff hc x

/-- A lower bound for every competitor, including competitors other than the new neighbor. -/
theorem margin_bound (hc : G.Connected) (h : Improves G H x) (y : V) :
    margin G x y (H.dist x y) ≤ total H y - total H x := by
  exact MedianStability.margin_bound hc h y

/-- Capped margins certify the median for simultaneous modifications. -/
theorem preserves (hc : G.Connected) (h : Improves G H x)
    (hm : ∀ y, ∀ r : ℕ, 1 ≤ r → r ≤ G.dist x y → 0 ≤ margin G x y r) :
    Median H x := by
  exact MedianStability.preserves hc h hm

/-- Direct insertion realizes the unit cap. -/
theorem endpoint_gap (hc : G.Connected) (x y : V) :
    total (G ⊔ edge x y) y - total (G ⊔ edge x y) x = margin G x y 1 := by
  exact MedianStability.endpoint_gap hc x y

/-- At eccentricity at most two the majority condition is exact. -/
theorem stable_iff (hc : G.Connected) (hr : ∀ v, G.dist x v ≤ 2) :
    (∀ H : SimpleGraph V, Improves G H x → Median H x) ↔ Unbeaten G x := by
  exact MedianStability.stable_iff hc hr

/-- Quantitative loss under every allowed improvement, including batches of insertions. -/
theorem loss_bound {y : V} (hc : G.Connected) (hr : ∀ v, G.dist x v ≤ 2)
    (hx : ∀ v, v ≠ x → total G x < total G v) (h : Improves G H x)
    (lose : total H y < total H x) :
    3 * (total H x - total H y) + 7 ≤ (Fintype.card V : ℤ) := by
  exact MedianStability.loss_bound hc hr hx h lose

/-- The switch costs the pivot an additional unit compared with direct insertion. -/
theorem switch_bound {y : V} (hc : G.Connected) (hr : ∀ v, G.dist x v ≤ 2)
    (hx : ∀ v, v ≠ x → total G x < total G v)
    (hne : x ≠ z) (zw : G.Adj z w) (fresh : ¬ G.Adj x z)
    (lose : total (switch G x z w) y < total (switch G x z w) x) :
    y = z ∧ 3 * (total (switch G x z w) x - total (switch G x z w) y) + 10 ≤
      (Fintype.card V : ℤ) := by
  exact MedianStability.switch_bound hc hr hx hne zw fresh lose

/-- Joint equality in the insertion and switch bounds. -/
theorem switch_loss (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x z w : V),
      Fintype.card V = 3 * m + 10 ∧ G.Connected ∧ x ≠ z ∧ G.Adj x w ∧ G.Adj z w ∧
      ¬ G.Adj x z ∧ G.dist x w < G.dist x z ∧
      (∀ v, G.dist x v ≤ 2) ∧ (∀ v, v ≠ x → total G x < total G v) ∧
      (switch G x z w).Connected ∧ total (switch G x z w) x < total G x ∧
      total (switch G x z w) z + m = total (switch G x z w) x ∧
      total (G ⊔ edge x z) z + m + 1 = total (G ⊔ edge x z) x := by
  exact MedianStability.switch_loss m

/-- At eccentricity three even a strict majority against every rival can fail. -/
theorem majority_loss :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x z y : V),
      G.Connected ∧ x ≠ z ∧ ¬ G.Adj x z ∧ y ≠ z ∧ G.dist x y = 3 ∧
      (∀ v, G.dist x v ≤ 3) ∧ (∀ v, v ≠ x → total G x < total G v) ∧
      (∀ v, v ≠ x → 0 < margin G x v 1) ∧ Unbeaten G x ∧
      total (G ⊔ edge x z) y < total (G ⊔ edge x z) x := by
  exact MedianStability.majority_loss

end MedianStabilityChallenge
