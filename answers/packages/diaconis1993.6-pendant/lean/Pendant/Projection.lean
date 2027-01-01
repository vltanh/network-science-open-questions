module

public import Pendant.Comparison
public import Pendant.Linear

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma extra_cost (G : SimpleGraph V) (H : Finset V) (s e a z : ℝ) (c : V → ℝ)
    (hn : 0 < (Fintype.card V : ℝ)) (hs : 0 < s) (he : s ≤ e)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ))
    (hc : ∑ i, c i = 0) (ha : ∑ i ∈ H, c i = H.card * a) :
    let θ := H.card * (e-s) / (Fintype.card V * s + H.card * (e-s))
    s*(∑ i, c i^2) + Fintype.card V*s*θ*a^2 ≤ vertexCost G c z := by
  let w := H.card * (e-s)
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := hn
  have hw : 0 ≤ w := mul_nonneg (by positivity) (sub_nonneg.mpr he)
  have hmin : n*s*(w/(n*s+w))*a^2 ≤ n*s*z^2 + w*(a-z)^2 := by
    have hp : 0 < n*s+w := by positivity
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    apply (div_le_iff₀ hp).mpr
    linarith only [sq_nonneg ((n*s+w)*z - w*a)]
  have hp : H.card*(a-z)^2 ≤ ∑ i ∈ H, (c i-z)^2 := by
    have hx := sum_nonneg (s := H) (fun i _ => sq_nonneg (c i-a))
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,ha,
      sum_const,nsmul_eq_mul] at hx ⊢
    linarith only [hx]
  calc
    _ ≤ s*(∑ i, (c i-z)^2) + (e-s)*(∑ i ∈ H, (c i-z)^2) := by
      rw [constants_orthogonal univ c hc z,card_univ]
      unfold n w at hmin
      linarith only [hmin, mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr he)]
    _ ≤ _ := by
      rw [← Fintype.sum_ite_mem H, mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ H
      · rw [ite_eq_left hi]
        linarith only [mul_le_mul_of_nonneg_right (hH i hi) (sq_nonneg (c i-z))]
      · rw [ite_eq_right hi,mul_zero,add_zero]
        exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

/-- The counting-measure projection onto the occupation variables.
See `lem:projection`. -/
theorem projection {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hf : ∑ A ∈ layer V r, f A = 0) :
    let F := linearPart r f
    let R := fun A => f A - F A
    let c := siteMean r f
    let b := siteCount V r / projectionScale V r
    (∑ i, c i) = 0 ∧ (∑ A ∈ layer V r, R A) = 0 ∧ (∀ i, siteTotal r R i = 0) ∧
    (∑ A ∈ layer V r, f A ^ 2) = (∑ A ∈ layer V r, F A ^ 2) + ∑ A ∈ layer V r, R A ^ 2 ∧
    (∑ A ∈ layer V r, F A ^ 2) = b * ∑ i, c i ^ 2 ∧
    exclusionEnergy G r f = exclusionEnergy G r F + exclusionEnergy G r R ∧
    exclusionEnergy G r F = b * vertexEnergy G c := by
  let F := linearPart r f
  let R := fun A => f A - F A
  have hz := linear_fibers r f hr hn hf
  have he : ∀ A, R A = f A - linearPart r f A := fun _ => rfl
  obtain ⟨horth,hnorm⟩ := linear_norms r f R hn hz he
  refine ⟨siteMean_sum r f hf,?_,hz,horth,hnorm,?_,?_⟩
  · simp only [sum_sub_distrib,hf,linear_centered r f hr hf,sub_self]
  · rw [exclusionEnergy,exclusionEnergy,exclusionEnergy,← add_div,← sum_add_distrib]
    apply congrArg (· / (2:ℝ))
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hij : G.Adj i j
    · simp only [ite_eq_left hij]
      exact (linear_move r f R hr hn hz he i j hij.ne).1
    · simp [hij]
  · rw [exclusionEnergy,vertexEnergy,← mul_div_assoc,mul_sum]
    apply congrArg (· / (2:ℝ))
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases hij : G.Adj i j
    · simp only [ite_eq_left hij]
      exact (linear_move r f R hr hn hz he i j hij.ne).2
    · simp [hij]

/-- Cost of the mean occupation coefficient on a set of high degree.
See `lem:projection-bound`. -/
theorem projectionBound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (H : Finset V) (s e γ a : ℝ)
    (hr : 0 < r) (hn : r < Fintype.card V) (hf : ∑ A ∈ layer V r, f A = 0)
    (ha : ∑ i ∈ H, siteMean r f i = H.card * a) (hs : 0 < s) (he : s ≤ e)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let θ := H.card * (e-s) / (Fintype.card V * s + H.card * (e-s))
    s*γ*((∑ A ∈ layer V r, f A ^ 2) +
      (r:ℝ)*(layer V r).card / projectionScale V r * θ * a^2) ≤ exclusionEnergy G r f := by
  let θ := H.card * (e-s) / (Fintype.card V * s + H.card * (e-s))
  let F := linearPart r f
  let R := fun A => f A - F A
  let c := siteMean r f
  let b := siteCount V r / projectionScale V r
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hb : 0 < b := div_pos (siteCount_pos r hn) (scale_pos r hr hn)
  obtain ⟨hc,hR,_,hnorm,hlin,hE,hEF⟩ := projection G r f hr hn hf
  obtain ⟨z,hz⟩ := hw c
  have hco := extra_cost G H s e a z c hp hs he hd hH hc ha
  have hvertex : γ*(s*(∑ i, c i^2) + Fintype.card V*s*θ*a^2) ≤ vertexEnergy G c :=
    (mul_le_mul_of_nonneg_left hco hγ.le).trans hz
  have hunit : Controls vertexCounting (vertexEnergy G) (s*γ) := by
    intro g
    obtain ⟨u,hu⟩ := hw g
    refine ⟨u, le_trans ?_ hu⟩
    rw [mul_comm s,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hγ.le
    rw [vertexCounting,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
  obtain ⟨u,hu⟩ := (countingComparison G r hr hn _).mp hunit R
  have hrem : s*γ*(∑ A ∈ layer V r, R A ^ 2) ≤ exclusionEnergy G r R := by
    rw [exclusionCounting,constants_orthogonal _ R hR] at hu
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (mul_pos hs hγ).le) hu
  have hscale : (r:ℝ)*(layer V r).card / projectionScale V r = Fintype.card V*b := by
    rw [← siteCount_identity r hr hn,mul_div_assoc]
  rw [hnorm,hlin,hE,hEF,hscale]
  change s*γ*(b*(∑ i, c i^2) + (∑ A ∈ layer V r, R A ^ 2) +
    Fintype.card V*b*θ*a^2) ≤ b*vertexEnergy G c + exclusionEnergy G r R
  linarith only [hrem, mul_le_mul_of_nonneg_left hvertex hb.le]

end Pendant
