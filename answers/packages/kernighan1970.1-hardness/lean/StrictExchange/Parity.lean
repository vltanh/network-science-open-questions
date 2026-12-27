module

public import StrictExchange.Simulation

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

variable {X : Type} [Fintype X] {G : SimpleGraph X} {x : X → Bool} {u v : X}

def edgeCut (G : SimpleGraph X) (x : X → Bool) (u v : X) :=
  bit (G.Adj u v) * bit (x u ≠ x v)

def boundary (G : SimpleGraph X) (x : X → Bool) (u : X) :=
  ∑ v, edgeCut G x u v

omit [Fintype X] in
theorem edge_sym (G : SimpleGraph X) (x : X → Bool) (u v : X) :
    edgeCut G x u v = edgeCut G x v u := by
  have sym : G.Adj u v ↔ G.Adj v u := ⟨fun e => e.symm, fun e => e.symm⟩
  rw [edgeCut, edgeCut, sym, bit_sym]

theorem from_side (G : SimpleGraph X) (x : X → Bool) (i : Bool) :
    cost G x = 2 * ∑ u, bit (x u = i) * boundary G x u := by
  rw [two_mul]
  unfold boundary
  simp only [mul_sum]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [edge_sym G x v u, ← add_mul, edgeCut]
  by_cases h : x u = x v
  · simp [h]
  have e : bit (x u = i) + bit (x v = i) = 1 := by
    revert h
    cases x u <;> cases x v <;> cases i <;> simp [bit]
  rw [e, one_mul]

theorem cubic_count (G : SimpleGraph X) (deg : ∀ u, #(univ.filter (G.Adj u)) = 3) (u : X) :
    ∑ v, bit (G.Adj u v) = 3 := by
  rw [sum_bits, deg]
  rfl

theorem sides (G : SimpleGraph X) (deg : ∀ u, #(univ.filter (G.Adj u)) = 3)
    (x : X → Bool) :
    cost G x = 6 * load x true -
      2 * ∑ u, ∑ v, bit (G.Adj u v ∧ x u = true ∧ x v = true) := by
  rw [from_side G x true, load, show (6 : ℤ) = 2 * 3 by rfl, mul_assoc, ← mul_sub, mul_sum _ _ (3 : ℤ),
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← cubic_count G deg u, sum_mul, ← sum_sub_distrib, boundary, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  cases hu : x u <;> cases hv : x v <;> simp [edgeCut, hu, hv]

theorem pairs_twice (A : X → X → Prop) (sym : ∀ u v, A u v → A v u)
    (irr : ∀ u, ¬A u u) : ∃ t : ℤ, (∑ u, ∑ v, bit (A u v)) = 2 * t := by
  let r := Fintype.equivFin X
  refine ⟨∑ u, ∑ v, bit (A u v ∧ r u < r v), ?_⟩
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have e : A v u ↔ A u v := ⟨sym _ _, sym _ _⟩
  rcases lt_trichotomy (r u) (r v) with h|h|h
  · simp [h, not_lt.mpr h.le]
  · obtain rfl := r.injective h
    simp [irr]
  · simp [h, not_lt.mpr h.le, e]

/-- At any fixed block size the ordered cost of a cubic bisection
    has a prescribed residue modulo four. See `lem:bisection`. -/
theorem bisection_cost (G : SimpleGraph X)
    (deg : ∀ u, #(univ.filter (G.Adj u)) = 3)
    (x : X → Bool) {n : ℕ} (bal : Balanced x n) :
    ∃ t : ℤ, cost G x = 6 * (n : ℤ) - 4 * t := by
  obtain ⟨t,eq⟩ := pairs_twice (fun u v => G.Adj u v ∧ x u = true ∧ x v = true)
    (fun _ _ e => ⟨e.1.symm, e.2.2, e.2.1⟩) (fun _ e => e.1.ne rfl)
  refine ⟨t, ?_⟩
  rw [sides G deg, bal, eq]
  ring

end StrictExchange
end
