module

public import TreeDemand.Tree

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeDemand

variable {V : Type}

private lemma directed (D : Reading V) (u x y v : V) (hu : u ≠ x) (hx : x ≠ y) (hy : y ≠ v) :
    34 ≤ price D.a D.b u x y v + 2*reward (D.lab u) (D.lab v) +
    6*(charge D u + charge D v) + 12*(charge D x + charge D y) := by
  obtain ⟨a,b⟩ := decode V D
  have p := localPrice (D.lab u) (D.lab x) (D.lab y) (D.lab v)
  unfold price at *
  linarith only [p, a u 0, a u 1, a v 0, a v 1, a x 0, a x 2, a y 1, a y 2,
    b u x hu, b x y hx, b y v hy]

/-- Two oriented prices yield the cut objective with charges at the participating vertices. See `lem:edge`. -/
theorem edge (V : Type) (D : Reading V) (z : Fin 6 → V) (hz : Function.Injective z) :
    68 ≤ edgeCost D z + 2*crossing (D.lab (z 0)) (D.lab (z 1)) + 12*∑ j, charge D (z j) := by
  have h := directed D (z 0) (z 2) (z 3) (z 1) (hz.ne (by decide)) (hz.ne (by decide))
    (hz.ne (by decide))
  have h' := directed D (z 1) (z 4) (z 5) (z 0) (hz.ne (by decide)) (hz.ne (by decide))
    (hz.ne (by decide))
  unfold edgeCost
  rw [← (attain (D.lab (z 0)) (D.lab (z 1))).2]
  simp [Fin.sum_univ_succ]
  linarith

private lemma sum_charges [Fintype V] {E : Type} [Fintype E] (D : Reading V)
    (z : E → Fin 6 → V) (Δ : ℕ) (hc : ∀ x, occurrences z x ≤ Δ) :
    ∑ e, ∑ j, charge D (z e j) ≤ 2*Δ := by
  have h : (∑ e, ∑ j, charge D (z e j)) = ∑ x, occurrences z x * charge D x := by
    simp only [occurrences, sum_mul]
    rw [sum_comm (s := (univ : Finset V))]
    apply sum_congr rfl
    intro e _
    rw [sum_comm (s := (univ : Finset V))]
    simp [ite_mul]
  rw [h]
  calc
    _ ≤ ∑ x, Δ * charge D x := sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hc x)
    _ = Δ * ∑ x, charge D x := by rw [mul_sum]
    _ ≤ 2*Δ := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (chargeBound V D)

/-- The error is controlled by the maximum number of appearances of a vertex. See `thm:aggregate`. -/
theorem aggregate (V E : Type) [Fintype V] [Fintype E] (D : Reading V)
    (z : E → Fin 6 → V) (hz : ∀ e, Function.Injective (z e)) (Δ : ℕ)
    (hc : ∀ x, occurrences z x ≤ Δ) :
    68 * Fintype.card E ≤ (∑ e, edgeCost D (z e)) +
    2*(∑ e, crossing (D.lab (z e 0)) (D.lab (z e 1))) + 24*Δ := by
  have h := sum_le_sum (s := univ) fun e _ => edge V D (z e) (hz e)
  simp only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum] at h
  linarith only [h, sum_charges D z Δ hc]

end TreeDemand
