module

public import DisjointDensity.Reduction

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V C : Type}

private theorem redraw [Fintype V] [Fintype C] (x : V) (F : (V → C) → ℕ) :
    (∑ f, F f) * Fintype.card C = ∑ f, ∑ c, F (Function.update f x c) := by
  let g : ((V → C) × C) → ((V → C) × C) :=
    fun p => (Function.update p.1 x p.2, p.1 x)
  have h : Function.LeftInverse g g := by
    rintro ⟨f,c⟩
    simp [g]
  let e : Equiv.Perm ((V → C) × C) := ⟨g, g, h, h⟩
  have he := Equiv.sum_comp e (fun p => F p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  change _ = ∑ f, ∑ c, F (e (f,c)).1
  rw [he]
  simp [← Finset.mul_sum]
  exact mul_comm _ _

private theorem one_count [Fintype V] [Fintype C] (x : V) (b : C → ℕ) :
    (∑ f : V → C, b (f x)) * Fintype.card C = Fintype.card (V → C) * ∑ c, b c := by
  rw [redraw x (fun f => b (f x))]
  simp

private theorem two_count [Fintype V] [Fintype C] (x y : V) (h : x ≠ y) (b : C → C → ℕ) :
    (∑ f : V → C, b (f x) (f y)) * Fintype.card C ^ 2 =
      Fintype.card (V → C) * ∑ c, ∑ d, b c d := by
  rw [sq, ← mul_assoc, redraw x (fun f => b (f x) (f y))]
  simp only [Function.update_self, Function.update_of_ne h.symm]
  rw [sum_comm, sum_mul, mul_sum]
  exact sum_congr rfl fun i _ => one_count y (b i)

private theorem arcs_sum [DecidableEq V] [Fintype V] (H : Arc V) (S T : Finset V) :
    edges H S T = ∑ x, ∑ y, if x ∈ S ∧ y ∈ T ∧ H x y then 1 else 0 := by
  rw [← Fintype.sum_prod_type' (fun x y => if x ∈ S ∧ y ∈ T ∧ H x y then 1 else 0),
    sum_boole, Nat.cast_id]
  unfold edges
  congr 1
  ext p
  simp [and_assoc]

/-- The projection counts scale once per vertex and twice per loopless arc. See `lem:sample`. -/
theorem sampleCounts (V C : Type) [Fintype V] [Fintype C] (H : Arc V)
    (h : ∀ u, ¬ H u u) (S T : Finset (V × C)) :
    (∑ f : V → C, #(sample S f)) * Fintype.card C = Fintype.card (V → C) * #S ∧
    (∑ f : V → C, edges H (sample S f) (sample T f)) * Fintype.card C ^ 2 =
      Fintype.card (V → C) * edges (blow C H) S T := by
  constructor
  · have hs : #S = ∑ x, ∑ c, if (x,c) ∈ S then 1 else 0 := by
      rw [← Fintype.sum_prod_type' (fun x c => if (x,c) ∈ S then 1 else 0)]
      simp
    have hs' (f : V → C) : #(sample S f) = ∑ x, if (x,f x) ∈ S then 1 else 0 := by
      simp [sample]
    simp only [hs', hs]
    rw [sum_comm, sum_mul, mul_sum]
    exact sum_congr rfl fun x _ => one_count x (fun c => if (x,c) ∈ S then 1 else 0)
  · simp only [arcs_sum, sample, mem_filter, mem_univ, true_and,
      Fintype.sum_prod_type, blow]
    rw [sum_comm, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [sum_comm]
    rw [sum_comm, sum_mul, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases he : x = y
    · simp [he, h]
    exact two_count x y he (fun c d => if (x,c) ∈ S ∧ (y,d) ∈ T ∧ H x y then 1 else 0)

end DisjointDensity
