module

public import ReceiverTest.ColumnPoissonTail
public import ReceiverTest.ColumnBlocks

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

open Matching

variable {n : ℕ} {x : Fin n → ℝ} {b C r : ℝ}

def cap (C r : ℝ) (n : ℕ) := C*(r^2/n)

def localCost (x : Fin n → ℝ) (C r : ℝ) (i j : Fin n) :=
  (if i = j then x i else 0) + (rateBound C+width C)*cap C r n^2

def costFactor (C : ℝ) := C + (rateBound C+width C)*C^2

namespace Control

variable (h : Control x b C r)

include h

lemma cap_ge (i : Fin n) : x i ≤ cap C r n := by
  unfold cap
  rw [h.total]
  exact h.rate i

lemma bound_cost (i j : Fin n) :
    MeanBound (experiment x b) (difference x b i j)
      ((if i = j then x i else 0) + rateBound C*cap C r n^2) := by
  have hc := h.Cpos
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have ht : 0 < rateBound C := by unfold rateBound; positivity
  by_cases hij : i = j
  · subst j
    obtain ⟨hi,he⟩ := diagonal_error x b h.positive i
    rw [ite_eq_left rfl]
    exact ⟨fun _ => abs_nonneg _,hi,he.trans_le (le_add_of_nonneg_right (by positivity))⟩
  let B := min (cap C r n) (C^2)
  have hb (i) : x i ≤ B := le_min (h.cap_ge i) (h.hx i).2
  have hb₀ := (h.hx i).1.trans_le (hb i)
  rw [ite_eq_right hij,zero_add]
  refine ⟨fun _ => abs_nonneg _,(discrepancy _ _ h.positive i j hij).1,?_⟩
  exact (mismatch_bound x b h.positive h.hb.2 hb (min_le_right _ _) i j hij).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₀.le (min_le_left _ _) 2) ht.le)

lemma charge_estimate (i j : Fin n) :
    MeanBound (experiment x b)
      (fun w => charge (input x b i j w) (poissonInput x i j w))
      (2*width C^3 * localCost x C r i j) := by
  have he := h.bound_cost i j
  let e := (if i = j then x i else 0) + rateBound C*cap C r n^2
  have hp : |center x b i j - x i| ≤ e := by
    have hi := h.signal_mean i j
    have hy := count_mean x b i j (h.hx i).1
    have h₀ := he.absolute (g := fun w => signal x b i j w - counts w (i,j)) (fun _ => le_rfl)
    rw [integral_sub hi.1 hy.1,hi.2,hy.2] at h₀
    exact h₀.2
  have hw : 0 < width C := by unfold width; positivity
  have ht := repeated_estimate (experiment x b) _ _ (h.hx i).1 (count_law x b i j)
  have hc := (MeanBound.constant (P := experiment x b) _ (abs_nonneg (center x b i j - x i))).relax hp
  have h₁ := ((he.add hc).add ht).scale (width C^3) (by positivity)
  refine (h₁.relax ?_).dominate (fun _ => charge_nonneg _ _) ?_
  · have ha : x i + 2 ≤ width C := by unfold width;linarith [(h.hx i).2]
    have h₂ := mul_le_mul (pow_le_pow_left₀ (h.hx i).1.le (h.cap_ge i) 2)
      ha (by linarith [(h.hx i).1]) (by positivity)
    unfold localCost e
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ width C^3 by positivity)]
  · intro w
    exact charge_bound (h.hx i).1 (h.hx i).2 (h.center_bound i j).1
      (h.center_bound i j).2.1 (binary x b i j w) _

lemma sum_local (j : Fin n) :
    ∑ i, localCost x C r i j ≤ costFactor C * r^4 / n := by
  have hr := h.hr
  have hc := h.Cpos
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  simp only [localCost,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₁ : x j ≤ C*r^4/n := by
    refine (h.cap_ge j).trans ?_
    rw [cap,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (by norm_num)) hc.le) hn.le
  apply le_trans (add_le_add_left h₁ _)
  unfold cap costFactor
  exact le_of_eq (by field_simp)

end Control

end ColumnCenter

end ReceiverTest
