module

public import Pendant.Scalar
public import Pendant.Concentration

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma degree_sum (G : SimpleGraph V) (i : V) :
    (G.degree i : ℝ) = ∑ j, if G.Adj i j then 1 else 0 := by
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one,← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2
  ext j
  simp only [SimpleGraph.mem_neighborFinset,mem_filter,mem_univ,true_and]

omit [DecidableEq V] in
lemma degree_cap (G : SimpleGraph V) (i : V) : (G.degree i : ℝ) ≤ Fintype.card V := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact_mod_cast card_le_univ _

private def outside (G : SimpleGraph V) (H : Finset V) (i : V) : ℝ :=
  ∑ j ∈ Hᶜ, if G.Adj i j then 1 else 0

private lemma outside_bounds (G : SimpleGraph V) (H : Finset V) (i : V) :
    0 ≤ outside G H i ∧ outside G H i ≤ Fintype.card V ∧
    (G.degree i : ℝ) ≤ H.card + outside G H i := by
  refine ⟨sum_nonneg fun _ _ => by split <;> norm_num, ?_, ?_⟩
  · have h := degree_cap G i
    rw [degree_sum] at h
    exact le_trans (sum_le_univ_sum_of_nonneg fun j => by split <;> norm_num) h
  · rw [degree_sum,← sum_add_sum_compl H]
    apply add_le_add_left
    calc
      _ ≤ ∑ _ ∈ H, (1:ℝ) := sum_le_sum fun j _ => by split <;> norm_num
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]

private lemma outside_total (G : SimpleGraph V) (H : Finset V) (e : ℝ) (he : 0 < e)
    (hl : ∀ i ∉ H, (G.degree i : ℝ) ≤ e) :
    (∑ i ∈ H, outside G H i) ≤ Fintype.card V * e := by
  unfold outside
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ Hᶜ, e := by
      apply sum_le_sum
      intro j hj
      have h := hl j (mem_compl.mp hj)
      rw [degree_sum] at h
      have heq : (∑ i ∈ H, if G.Adj i j then (1:ℝ) else 0) =
          ∑ i ∈ H, if G.Adj j i then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases h : G.Adj i j
        · simp only [ite_eq_left h,ite_eq_left h.symm]
        · simp [h,show ¬ G.Adj j i from fun p => h p.symm]
      rw [heq]
      exact le_trans (sum_le_univ_sum_of_nonneg fun i => by split <;> norm_num) h
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ Hᶜ) he.le

lemma average_split (G : SimpleGraph V) (H : Finset V) (e : ℝ)
    (hn : 0 < (Fintype.card V : ℝ)) (he : 0 < e) (hl : ∀ i ∉ H, (G.degree i : ℝ) ≤ e) :
    averageDegree G ≤ H.card + e := by
  apply (div_le_iff₀ hn).mpr
  rw [← sum_add_sum_compl H,add_mul]
  apply add_le_add
  · have h := sum_le_sum (s := H) (fun i _ => degree_cap G i)
    rwa [sum_const,nsmul_eq_mul] at h
  · have h := sum_le_sum (s := Hᶜ) (fun i hi => hl i (mem_compl.mp hi))
    rw [sum_const,nsmul_eq_mul] at h
    rw [mul_comm e]
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ Hᶜ) he.le)

private lemma high_bound (G : SimpleGraph V) (H : Finset V) (e : ℝ) (he : 0 < e)
    (hl : ∀ i ∉ H, (G.degree i : ℝ) ≤ e) (g : V → ℝ) (c T : ℝ)
    (hc : (∑ i ∈ H, (g i-c)^2) ≤ T) :
    (∑ i ∈ H, (G.degree i : ℝ)*g i^2) ≤ H.card*(∑ i ∈ H, g i^2) +
      2*Fintype.card V*T + 2*Fintype.card V*e*c^2 := by
  calc
    _ ≤ ∑ i ∈ H, (H.card*g i^2 + 2*Fintype.card V*(g i-c)^2 +
        2*outside G H i*c^2) := by
      apply sum_le_sum
      intro i _
      obtain ⟨hq,hu,hd⟩ := outside_bounds G H i
      linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (g i)),
        mul_le_mul_of_nonneg_right hu (sq_nonneg (g i-c)),
        mul_nonneg hq (sq_nonneg (g i-2*c))]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,← mul_sum]
      linarith only [mul_le_mul_of_nonneg_right (outside_total G H e he hl) (sq_nonneg c),
        mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

private lemma combine_high (m n e r S T U c : ℝ) (hm : 0 < m) (hmn : m ≤ n)
    (he : 0 < e) (hr : 0 ≤ r) (hS : 0 ≤ S) (hc : m*c^2 ≤ 2*r*S+2*T) :
    m*U + 2*n*T + 2*n*e*c^2 + e*(r*S) ≤
      n*(m/n*U + 5*r*e/m*S + (2+4*e/m)*T) := by
  have hn := hm.trans_le hmn
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ n*e),
    mul_le_mul_of_nonneg_right hmn (by positivity : 0 ≤ e*r*S)]

/-- Degree mass captured by high sites, with a finite error. See `lem:high`. -/
theorem highMass {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (H : Finset V) (e γ : ℝ) (hm : 0 < H.card)
    (he : 0 < e) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ)) (hl : ∀ i ∉ H, (G.degree i : ℝ) ≤ e)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let m := (H.card:ℝ)
    let n := (Fintype.card V:ℝ)
    exclusionCost G r f 0 ≤ n * (
      m/n * (∑ A ∈ layer V r, ((A ∩ H).card : ℝ) * f A ^ 2) +
      5*r*e/m * (∑ A ∈ layer V r, f A ^ 2) + (2+4*e/m)*exclusionEnergy G r f/(e*γ)) := by
  let g := tagged r f
  let S := ∑ A ∈ layer V r, f A ^ 2
  let T := exclusionEnergy G r f / (e*γ)
  have hp : (0:ℝ) < H.card := by exact_mod_cast hm
  have hn : (H.card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ H
  obtain ⟨hen,hS,hcost⟩ := occupation G r f
  have hlayer : (∑ i ∈ H, g i ^ 2) =
      ∑ A ∈ layer V r, ((A ∩ H).card:ℝ) * f A^2 := by
    rw [siteTotal_inter]
    apply sum_congr rfl
    intro i _
    exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨c,hc⟩ := hw g
  have hvar : (∑ i ∈ H, (g i-c)^2) ≤ T := by
    apply (le_div_iff₀ (mul_pos he hγ)).mpr
    rw [mul_comm _ (e*γ),mul_comm e,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (degree_subset G g H e c hH) hγ.le).trans
      (hc.trans hen)
  have hnorm (W : Finset V) : (∑ i ∈ W, g i^2) ≤ r*S :=
    (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq hS
  have hcenter : H.card*c^2 ≤ 2*r*S+2*T := by
    have h : (∑ _ ∈ H, c^2) ≤ ∑ i ∈ H, (2*g i^2+2*(g i-c)^2) :=
      sum_le_sum fun i _ => by linarith only [sq_nonneg (2*g i-c)]
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at h
    linarith only [h,hnorm H,hvar]
  have hlow : (∑ i ∈ Hᶜ, (G.degree i : ℝ)*g i^2) ≤ e*(r*S) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hnorm Hᶜ) he.le)
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (hl i (mem_compl.mp hi)) (sq_nonneg _)
  dsimp only
  rw [← hcost,← sum_add_sum_compl H,← hlayer,mul_div_assoc _ (exclusionEnergy G r f)]
  exact (add_le_add (high_bound G H e he hl g c T hvar) hlow).trans
    (combine_high _ _ e r S T _ c hp hn he (by positivity)
      (sum_nonneg fun _ _ => sq_nonneg _) hcenter)

end Pendant
