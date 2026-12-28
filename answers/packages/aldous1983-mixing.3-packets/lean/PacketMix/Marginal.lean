module

public import PacketMix.Divergence

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PacketMix

variable {V : Type} [Fintype V]

/-- A row entropy defect is controlled by comparisons with the other rows. See `lem:marginal`. -/
theorem marginal {V : Type} [Fintype V] [Nonempty V] (p : V → V → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (hr : ∀ i, ∑ x, p i x = 1)
    (hc : ∀ x, ∑ i, p i x = 1) (j : V) :
    let n : ℝ := Fintype.card V
    n * (∑ x, p j x * Real.log (p j x / (1/n))) ≤
      (9 + 4 * Real.log n) * ∑ i, ∑ x, hell (p j x) (p i x) := by
  let n : ℝ := Fintype.card V
  have hn : 1 ≤ n := by
    change 1 ≤ (Fintype.card V : ℝ)
    exact_mod_cast Fintype.card_pos (α := V)
  have hn' : 0 < n := by linarith
  let c := 9 + 4 * Real.log n
  have hc' : 0 ≤ c := by unfold c; linarith [Real.log_nonneg hn]
  have en : n * (1/n) = 1 := by field_simp
  have eq : (∑ x, p j x * Real.log (p j x / (1/n))) =
      ∑ x, cost (p j x) (1/n) := by
    unfold cost
    rw [sum_add_distrib, sum_sub_distrib, hr j, sum_const, card_univ, nsmul_eq_mul]
    change _ = _ - 1 + n * (1/n)
    rw [en]
    ring
  change n * (∑ x, p j x * Real.log (p j x / (1/n))) ≤ c * _
  rw [eq, sum_comm (f := fun i x => hell (p j x) (p i x)), mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h₁ : p j x ≤ 1 :=
    (single_le_sum (f := p j) (fun i _ => hp j i) (mem_univ x)).trans (hr j).le
  have h₂ := projection (fun _ : V => p j x) (fun i => p i x)
    (fun _ => hp j x) (fun i => hp i x)
  rw [hc x, sum_const, card_univ, nsmul_eq_mul] at h₂
  have hs : hell (n * p j x) 1 = n * hell (p j x) (1/n) := by
    conv_lhs => arg 2; rw [← en]
    unfold hell
    rw [Real.sqrt_mul hn'.le, Real.sqrt_mul hn'.le, ← mul_sub, mul_pow,
      Real.sq_sqrt hn'.le]
  calc
    n * cost (p j x) (1/n) ≤ n * (c * hell (p j x) (1/n)) :=
      mul_le_mul_of_nonneg_left (uniform_cost _ _ hn (hp j x) h₁) hn'.le
    _ = c * hell (n * p j x) 1 := by rw [hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hc'

end PacketMix
