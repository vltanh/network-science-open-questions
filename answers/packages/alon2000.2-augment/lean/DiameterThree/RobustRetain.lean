module

public import DiameterThree.RobustCost
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace DiameterThree.Robust

open Finset DiameterThree.Compress
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

/-- Retain rows with surplus at most d. -/
def retain (S : Finset V) (B : Kernel V) (d : ℝ) : Finset V :=
  S.filter fun i => surplus B i ≤ d

lemma retain_subset (S : Finset V) (B : Kernel V) (d : ℝ) :
    retain S B d ⊆ S := filter_subset _ _

lemma retain_budget (S : Finset V) (B : Kernel V) (d : ℝ) :
    (∑ i ∈ retain S B d, surplus B i) ≤ ∑ i ∈ S, surplus B i :=
  sum_le_sum_of_subset_of_nonneg (retain_subset S B d) fun i _ _ => surplus_nonneg B i

lemma discarded (S : Finset V) (B : Kernel V) (d : ℝ) :
    d * (#(retain S B d)ᶜ : ℝ) ≤ d * (#Sᶜ : ℝ) + ∑ i ∈ S, surplus B i := by
  let T := retain S B d
  have h : #(Tᶜ) = #Sᶜ + #(S \ T) := by
    have a := card_add_card_compl S
    have b := card_add_card_compl T
    have c := card_sdiff_of_subset (retain_subset S B d)
    change #(S \ T) = #S - #T at c
    have e : #T ≤ #S := card_le_card (retain_subset S B d)
    omega
  have hc : (#Tᶜ:ℝ) = (#Sᶜ:ℝ) + (#(S \ T):ℝ) := by exact_mod_cast h
  have a : ∑ _i ∈ S \ T, d ≤ ∑ i ∈ S, surplus B i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := T))
      (fun i _ _ => surplus_nonneg B i))
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    exact (not_le.mp (fun e => hni (mem_filter.mpr ⟨hi,e⟩))).le
  rw [sum_const, nsmul_eq_mul, mul_comm] at a
  change d * (#Tᶜ : ℝ) ≤ _
  rw [hc, mul_add]
  exact add_le_add le_rfl a

lemma size_bound {d n a b r w ε : ℝ} (hd : 1 ≤ d) (hn : Real.sqrt d ≤ n)
    (hε : 0 < ε) (ha : 0 ≤ a) (hw : 0 ≤ w) (hb : b ≤ a * (d + 1))
    (hr : d*r ≤ d*b + w) (hg : w + a*ε*d^2 ≤ n * Real.sqrt d) :
    (8*r+4) * Real.sqrt d ≤ (12 + 16/ε) * n := by
  have hd0 : 0 < d := by linarith
  have hu : d*r ≤ 2 * (a*d^2) + w := by
    linarith only [hr, mul_le_mul_of_nonneg_left hb hd0.le,
      mul_le_mul_of_nonneg_left hd (mul_nonneg ha hd0.le)]
  have hw' : w ≤ n * Real.sqrt d := le_trans (le_add_of_nonneg_right (by positivity)) hg
  have ha' : a*d^2 ≤ n * Real.sqrt d / ε := by
    rw [le_div_iff₀ hε]
    linarith only [hw,hg]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos hd0)
  rw [mul_assoc, ← sq, Real.sq_sqrt hd0.le]
  simp only [div_eq_mul_inv] at ha' ⊢
  linarith only [hu, ha', hw', mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg d),
    Real.sq_sqrt hd0.le]

end
end DiameterThree.Robust
