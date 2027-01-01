module

public import CliqueSubdivisions.GrowingPivotGraph

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Forest Pivot

variable {n D B b k : ℕ}

lemma step_charge (D B b k : ℕ) (L : ℝ) (m : Fin (n.choose 2)) :
    ((m.val:ℝ)+1) * prob uniformOrder (failure D B b k L m) =
      ∑ S, prefixLaw m S * charge D B b k L S := by
  let c := (Fintype.card (Ordering n) : ℝ)⁻¹
  let w (S : EdgeSet n) := if good D B k L S ∧ missing D B b S then c else 0
  rw [prefix_expectation]
  refine Eq.trans ?_ ((reverse_sum (hubs D b) (hubs_mono _ _) m w).trans ?_)
  · congr 1
    unfold prob
    apply sum_congr rfl
    intro π _
    by_cases hp : atStep (hubs D b) π m
    · simp only [failure,hp,true_and,↓reduceIte]
      rfl
    simp [failure,hp]
  apply sum_congr rfl
  intro π _
  unfold w charge
  split <;> simp [uniformOrder,c,Ordering,mul_comm]

/-- At a demand step the error is uniform over the entire target class. -/
theorem failure_bound {n D B b k : ℕ} {L : ℝ} (hD : 4 ≤ D) (hb : b ≤ B)
    (hk : 65536 * (max D B + 1)^4 ≤ k) (hl : 0 ≤ L) (m : Fin (n.choose 2)) :
    ((m.val : ℝ) + 1) * prob uniformOrder (failure D B b k L m) ≤
      16 * (Arms.risk (max D B) k * (↑(b * D * (D + 1) : ℕ) * L)) := by
  rw [step_charge]
  exact finite_charge hD hb hk hl (prefixLaw m)
    (fun _ => prob_nonneg uniform_nonneg _) (prefix_total m) (prefix_const m)

lemma window_charge {a c C : ℝ} (hD : 4 ≤ D) (hb : b ≤ B)
    (hk : 65536*(max D B+1)^4 ≤ k) (hn : 0 < n)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) :
    ∑ m ∈ steps n D a c, prob uniformOrder (failure D B b k (C*factorD D n) m) ≤
      2*c*fee D B b k C := by
  let L := C*factorD D n
  have hr := factor_pos hn D
  have hn' : 0 < (n:ℝ) := by positivity
  have hl : 0 ≤ L := mul_nonneg hC hr.le
  calc
    _ ≤ ∑ _m ∈ steps n D a c, fee D B b k L / ((n:ℝ)/2) := by
      apply sum_le_sum
      intro m hm
      rw [le_div_iff₀ (by positivity),mul_comm]
      have hh : (n:ℝ) / 2 ≤ (m.val:ℝ)+1 := by
        refine (div_le_iff₀ (by norm_num)).mpr ?_
        rw [mul_comm]
        exact_mod_cast (step_pos hn ha hm).le
      exact (mul_le_mul_of_nonneg_right hh (prob_nonneg uniform_nonneg _)).trans
        (failure_bound hD hb hk hl m)
    _ ≤ c*width n D * (fee D B b k L / ((n:ℝ)/2)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (span hn ha hc)
        (div_nonneg (fee_nonneg _ _ _ _ hl) (by positivity))
    _ = _ := by
      unfold L fee width factorD
      rw [Real.rpow_sub hn',Real.rpow_one]
      unfold factorD at hr
      field_simp

lemma failed_at {a c C : ℝ} (π : Ordering n)
    (hp : coveredAll D B k a c C π) (hs : ¬ successAll D B π) :
    ∃ t ∈ (Icc 1 B) ×ˢ (steps n D a c),
      failure D B t.1 k (C * factorD D n) t.2 π := by
  by_contra he
  apply hs
  intro R hR H hH hd hb
  have hB : demand H D ≤ B :=
    (card_le_univ _).trans ((Fintype.card_fin R).le.trans hR)
  obtain ⟨m,hm,hf,hg⟩ := hp _ hb hB
  apply success_of_first hH hf
  rw [reveal_step]
  by_contra hno
  exact he ⟨(demand H D,m),mem_product.mpr ⟨mem_Icc.mpr ⟨hb,hB⟩,hm⟩,
    arrives_step hf,hg,R,hR,H,hH,hd,rfl,hno⟩

/-- Summing over positive demands and candidate steps costs no factor for
the number of target graphs. -/
theorem window_bound {n D B k : ℕ} {a c C : ℝ} (hD : 4 ≤ D)
    (hk : 65536 * (max D B + 1)^4 ≤ k) (hn : 0 < n)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) :
    prob uniformOrder (coveredAll (n := n) D B k a c C) ≤
      prob uniformOrder (successAll (n := n) D B) +
        ↑B * (2 * c * (16 * (Arms.risk (max D B) k * (↑(B * D * (D + 1) : ℕ) * C)))) := by
  refine (prob_union uniform_nonneg ((Icc 1 B) ×ˢ (steps n D a c))
    (fun t => failure D B t.1 k (C * factorD D n) t.2) failed_at).trans ?_
  apply add_le_add le_rfl
  rw [sum_product]
  calc
    _ ≤ ∑ _b ∈ Icc 1 B, 2*c*fee D B B k C := by
      apply sum_le_sum
      intro b hb
      have hb' := (mem_Icc.mp hb).2
      refine (window_charge hD hb' hk hn ha hc hC).trans ?_
      unfold fee
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hC)
          (Arms.risk_nonneg _ _)) (by norm_num)) (by positivity)
      exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb'))
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel];rfl

end

end CliqueSubdivisions.GrowingPivot
