module

public import Pendant.Tensor

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma restrictedTotal (r : ℕ) (d : V → ℝ) (f : Finset V → ℝ) (g : Finset V → V → ℝ)
    (hr : 0 < r) (hd : ∀ i, 0 ≤ d i)
    (hg : ∀ B ∈ layer V (r-1), ∀ i ∉ B, g B i = f (insert i B)) :
    (∑ A ∈ layer V r, (∑ i ∈ A, d i) * f A^2) ≤
      ∑ B ∈ layer V (r-1), ∑ i, d i * (g B i)^2 := by
  calc
    _ = ∑ B ∈ layer V (r-1), ∑ i ∈ Bᶜ, d i * f (insert i B)^2 := by
      rw [mark_sum (r-1) (fun B i => d i * f (insert i B)^2), Nat.sub_add_cancel hr]
      apply sum_congr rfl
      intro A _
      rw [sum_mul]
      exact sum_congr rfl (fun i hi => by rw [insert_erase hi])
    _ ≤ _ := by
      apply sum_le_sum
      intro B hB
      rw [sum_congr rfl (fun i hi => show d i * f (insert i B)^2 = d i * (g B i)^2 by
        rw [hg B hB i (mem_compl.mp hi)])]
      exact sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (hd i) (sq_nonneg _))

private lemma youngBound (x y δ : ℝ) (hδ : 0 < δ) :
    (x+y)^2 ≤ (1+δ)*x^2 + (1+1/δ)*y^2 := by
  field_simp
  linarith only [sq_nonneg (δ*x-y)]

private lemma sliceProjection (B : Finset V) (δ : ℝ) (u : V → ℝ)
    (f : Finset V → ℝ) (g : V → ℝ) (hδ : 0 < δ) (hu : ∑ i, u i^2 = 1)
    (hg : ∀ i ∉ B, g i = f (insert i B)) :
    (∑ i, u i*g i)^2 ≤ (1+δ)*(∑ i ∈ Bᶜ, u i*f (insert i B))^2 +
      (1+1/δ)*(∑ i ∈ B, g i^2) := by
  have t : ∑ i ∈ B, u i^2 ≤ 1 := hu ▸ sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have v : (∑ i ∈ B, u i*g i)^2 ≤ ∑ i ∈ B, g i^2 := by
    have b := sum_mul_sq_le_sq_mul_sq B u g
    exact b.trans (mul_le_of_le_one_left (sum_nonneg (fun _ _ => sq_nonneg _)) t)
  rw [← sum_compl_add_sum B (fun i => u i*g i),
    sum_congr (s₁ := Bᶜ) rfl (fun i hi =>
      show u i*g i = u i*f (insert i B) by rw [hg i (mem_compl.mp hi)])]
  exact (youngBound _ _ δ hδ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (by positivity)))

private lemma projectionTotal (r : ℕ) (δ K : ℝ) (u : V → ℝ) (f : Finset V → ℝ)
    (g : Finset V → V → ℝ) (hr : 0 < r) (hδ : 0 < δ) (hu : ∑ i, u i^2 = 1)
    (hc : ∑ A ∈ layer V r, (∏ i ∈ A, u i) * f A = 0)
    (hg : ∀ B ∈ layer V (r-1), ∀ i ∉ B, g B i = f (insert i B))
    (hK : (∑ B ∈ layer V (r-1), ∑ i ∈ B, (g B i)^2) ≤ K*∑ A ∈ layer V r, f A^2) :
    (∑ B ∈ layer V (r-1), (∑ i, u i*g B i)^2) ≤
      ((1+δ)*((r:ℝ)-1) + (1+1/δ)*K)*(∑ A ∈ layer V r, f A^2) := by
  have t := sum_le_sum (s := layer V (r-1))
    (fun B hB => sliceProjection B δ u f (g B) hδ hu (hg B hB))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at t
  rw [add_mul, mul_assoc (1+δ), mul_assoc (1+1/δ)]
  exact t.trans (add_le_add
    (mul_le_mul_of_nonneg_left (tensor r u f hr hu hc) (by positivity))
    (mul_le_mul_of_nonneg_left hK (by positivity)))

/-- Summing the walk bound over the slices costs a projection error controlled
by the norm of the extension on occupied sites. See `lem:slices`. -/
theorem slices {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (a b t δ K : ℝ) (u : V → ℝ) (f : Finset V → ℝ) (g : Finset V → V → ℝ)
    (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hu : ∑ i, u i^2 = 1)
    (h : ∀ v : V → ℝ, a*(∑ i, v i^2) - (a+b)*(∑ i, u i*v i)^2 ≤
      vertexEnergy G v - t*vertexCost G v 0)
    (hc : ∑ A ∈ layer V r, (∏ i ∈ A, u i) * f A = 0)
    (hg : ∀ B ∈ layer V (r-1), ∀ i ∉ B, g B i = f (insert i B))
    (hK : (∑ B ∈ layer V (r-1), ∑ i ∈ B, (g B i)^2) ≤ K*∑ A ∈ layer V r, f A^2) :
    t*exclusionCost G r f 0 +
      (a-((r:ℝ)-1)*b-(a+b)*(δ*((r:ℝ)-1)+(1+1/δ)*K))*(∑ A ∈ layer V r, f A^2) ≤
      ∑ B ∈ layer V (r-1), vertexEnergy G (g B) := by
  have s := sum_le_sum (s := layer V (r-1)) (fun B _ => h (g B))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum] at s
  have c := restrictedTotal r (fun _ => 1) f g hr (fun _ => zero_le_one) hg
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at c
  rw [sum_congr rfl (fun A hA =>
    show (A.card:ℝ)*f A^2 = (r:ℝ)*f A^2 by rw [mem_layer.mp hA]), ← mul_sum] at c
  have z : exclusionCost G r f 0 ≤ ∑ B ∈ layer V (r-1), vertexCost G (g B) 0 := by
    simp only [exclusionCost,occupiedDegree,vertexCost,sub_zero]
    exact restrictedTotal r (fun i => (G.degree i:ℝ)) f g hr (fun _ => by positivity) hg
  have p := projectionTotal r δ K u f g hr hδ hu hc hg hK
  linarith only [s, mul_le_mul_of_nonneg_left z ht, mul_le_mul_of_nonneg_left c ha,
    mul_le_mul_of_nonneg_left p (add_nonneg ha hb)]

end Pendant
