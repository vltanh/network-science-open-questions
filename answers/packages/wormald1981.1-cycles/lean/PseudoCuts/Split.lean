module

public import PseudoCuts.Patterns
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

def bridge (G : Graph V) (U : Finset V) : Graph V := G - (inside G U + inside G Uᶜ)

theorem bridge_valid (h : Valid G) (U : Finset V) : Valid (bridge G U) :=
  h.sub ((inside_valid h U).add (inside_valid h Uᶜ))

theorem bridge_sum (G : Graph V) (U : Finset V) :
    bridge G U + (inside G U + inside G Uᶜ) = G := by
  apply tsub_add_cancel_of_le
  intro i j
  by_cases h : i ∈ U <;> by_cases q : j ∈ U <;> simp [inside, h, q]

theorem bridge_total (h : Valid G) (U : Finset V) :
    total (degree (bridge G U)) = 2 * crossing G U := by
  have eq := congrArg (fun M ↦ total (degree M)) (bridge_sum G U)
  rw [total_add, total_add, inside_total, inside_total] at eq
  have a := add_volume G U
  have b := add_volume G Uᶜ
  rw [cross_symm h] at b
  have c : (∑ i ∈ U, degree G i) + (∑ i ∈ Uᶜ, degree G i) = total (degree G) :=
    sum_add_sum_compl _ _
  omega

theorem split_degree (G : Graph V) (U : Finset V) (i : V) :
    degree (bridge G U) i + (degree (inside G U) i + degree (inside G Uᶜ) i) =
      degree G i := by
  have eq := congrArg degree (bridge_sum G U)
  simp only [degree_add] at eq
  exact congrFun eq i

theorem same_sides (eq : degree G = degree H) (cut : bridge G U = bridge H U) :
    degree (inside G U) = degree (inside H U) ∧
    degree (inside G Uᶜ) = degree (inside H Uᶜ) := by
  have e (i : V) := split_degree G U i
  have f (i : V) := split_degree H U i
  constructor <;> ext i <;> specialize e i <;> specialize f i <;>
    rw [cut, eq] at e <;> by_cases h : i ∈ U <;>
      simp [inside_deg, h] at e f ⊢ <;> omega

def fixed (d : V → ℕ) (U : Finset V) (H : Graph V) : Finset (Graph V) :=
  (graphs d).filter fun G ↦ bridge G U = H

theorem split_count_le (h : G ∈ graphs d) (U : Finset V) :
    #(fixed d U (bridge G U)) ≤
      #(graphs (degree (inside G U))) * #(graphs (degree (inside G Uᶜ))) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun H ↦ (inside H U, inside H Uᶜ)) ?_ ?_
  · intro H hm
    obtain ⟨hh, cut⟩ := mem_filter.mp hm
    obtain ⟨v, e⟩ := mem_graphs.mp hh
    obtain ⟨a, b⟩ := same_sides (e.trans (mem_graphs.mp h).2.symm) cut
    exact mem_product.mpr ⟨mem_graphs.mpr ⟨inside_valid v U, a⟩,
      mem_graphs.mpr ⟨inside_valid v Uᶜ, b⟩⟩
  · intro H hh P hp eq
    obtain ⟨e, f⟩ := Prod.mk.inj eq
    rw [← bridge_sum H U, (mem_filter.mp hh).2, e, f, ← (mem_filter.mp hp).2, bridge_sum]

theorem factorial_split (a b R : ℕ) (h : a + b ≤ R) :
    (a + b).factorial ≤ R ^ a * b.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, Nat.factorial_succ, pow_succ', mul_assoc]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

theorem split_coeff (hd : ∀ i, degree G i ≤ R) (h : Valid G) (U : Finset V) :
    coeff (degree G) ≤ R ^ (2 * crossing G U) *
      (coeff (degree (inside G U)) * coeff (degree (inside G Uᶜ))) := by
  rw [← bridge_total h U]
  unfold coeff total
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod fun i _ ↦ ?_
  have p := factorial_split _ _ R ((split_degree G U i).le.trans (hd i))
  rw [split_degree] at p
  by_cases hi : i ∈ U <;> simpa [inside_deg, hi] using p

theorem split_scaled (h : G ∈ graphs d) (hd : ∀ i, d i ≤ R) (U : Finset V) :
    #(fixed d U (bridge G U)) * coeff d ≤
      R ^ (2 * crossing G U) * (scaled (degree (inside G U)) * scaled (degree (inside G Uᶜ))) := by
  have hs := split_count_le h U
  obtain ⟨hv, rfl⟩ := mem_graphs.mp h
  refine (Nat.mul_le_mul hs (split_coeff hd hv U)).trans_eq ?_
  unfold scaled
  ring

end PseudoCuts
