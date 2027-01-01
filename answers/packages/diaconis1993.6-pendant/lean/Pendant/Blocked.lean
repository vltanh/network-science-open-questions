module

public import Pendant.Vacancy

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

lemma extension_energy (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V)
    (g : V → ℝ) (a : ℝ) (free : ∀ x, x ∉ B → g x = f (insert x B))
    (same : ∀ {u v}, u ∈ B → v ∈ B → G.Adj u v → g u = g v)
    (charge : ∀ u x, u ∈ B → x ∉ B → (if G.Adj u x then (g u - g x)^2 else 0) ≤
      a * ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y) :
    vertexEnergy G g ≤ availableFlow G f B / 2 +
      a*(B.card:ℝ)*(∑ x ∈ Bᶜ, ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y) := by
  let Q := fun u v => if G.Adj u v then (g u-g v)^2 else (0:ℝ)
  have h₀ : (∑ u ∈ B, ∑ v ∈ B, Q u v) = 0 := by
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    by_cases h : G.Adj u v
    · simp [Q,h,same hu hv h]
    · simp [Q,h]
  have h₁ : (∑ x ∈ Bᶜ, ∑ y ∈ Bᶜ, Q x y) = availableFlow G f B := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    simp only [Q,free x (mem_compl.mp hx),
      free y (mem_compl.mp hy)]
  have h₂ : (∑ x ∈ Bᶜ, ∑ u ∈ B, Q x u) = ∑ u ∈ B, ∑ x ∈ Bᶜ, Q u x := by
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro x _
    by_cases h : G.Adj u x
    · simp only [Q,ite_eq_left h,ite_eq_left h.symm]
      ring
    · simp [Q,h,show ¬ G.Adj x u from fun p => h p.symm]
  have h₃ : (∑ u ∈ B, ∑ x ∈ Bᶜ, Q u x) ≤
      a*(B.card:ℝ)*(∑ x ∈ Bᶜ, ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y) := by
    calc
      _ ≤ ∑ _ ∈ B, ∑ x ∈ Bᶜ, a*∑ y ∈ (insert x B)ᶜ, pairCost G f B x y := by
        exact sum_le_sum fun u hu => sum_le_sum fun x hx =>
          charge u x hu (mem_compl.mp hx)
      _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_sum]; ring
  have hsplit (u : V) : (∑ v, Q u v) = (∑ v ∈ B, Q u v) + ∑ v ∈ Bᶜ, Q u v :=
    (sum_add_sum_compl B (Q u)).symm
  change (∑ u, ∑ v, Q u v) / 2 ≤ _
  rw [← sum_add_sum_compl B]
  simp_rw [hsplit,sum_add_distrib,h₀,h₁,h₂]
  linarith only [h₃]

lemma extended_energy (G : SimpleGraph V) (f : Finset V → ℝ) (B : Finset V) :
    vertexEnergy G (extendSite G f B) ≤ availableFlow G f B / 2 +
      3*(B.card:ℝ)*(∑ x ∈ Bᶜ, ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y) :=
  extension_energy G f B (extendSite G f B) 3 (extendSite_free G f B)
    (fun hu hv h => extendSite_equal G f B hu hv h)
    (fun _ _ hu hx => boundary_charge G f B hu hx)

/-- Extension of a one-site test across the occupied sites. See `lem:blocked`. -/
theorem blocked {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (f : Finset V → ℝ) :
    ∃ g : Finset V → V → ℝ, (∀ B i, i ∉ B → g B i = f (insert i B)) ∧
      (∑ B ∈ layer V k, vertexEnergy G (g B)) ≤
      (1 + 6*(k:ℝ)*(2*(k+1)+k*(k+1)^2)) * exclusionEnergy G (k+1) f := by
  refine ⟨extendSite G f, extendSite_free G f, ?_⟩
  calc
    _ ≤ ∑ B ∈ layer V k, (availableFlow G f B / 2 +
        3*(k:ℝ)*(∑ x ∈ Bᶜ, ∑ y ∈ (insert x B)ᶜ, pairCost G f B x y)) := by
      apply sum_le_sum
      intro B hB
      simpa only [mem_layer.mp hB] using extended_energy G f B
    _ = _ := by
      rw [sum_add_distrib,← sum_div,available_sum,← mul_sum,pairCost_sum]
      ring

end Pendant
