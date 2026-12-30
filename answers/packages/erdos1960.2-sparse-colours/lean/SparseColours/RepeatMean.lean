module

public import SparseColours.RepeatMeanBudget
public import SparseColours.RepeatMeanTails
public import SparseColours.RepeatMeanScale

/-! The displacement of the mean under sampling with replacement. -/

@[expose] public section
open Finset Filter Topology
noncomputable section

namespace SparseColours

namespace RepeatMean

open Occ
open Real (sqrt)

lemma estimate
    (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      let δ := drawMean q n r - meanAt q n r - (meanAt q n r / n)^2
      HasSum (drawSurvival q n r) (drawMean q n r) ∧
      -(C/n + C * sqrt ((r:ℝ)/n)) ≤ δ ∧ δ ≤ C/n := by
  obtain ⟨A,hA,ht⟩ := tails q
  obtain ⟨V,hV,hv⟩ := simple_variance q hq R
  obtain ⟨G,_,_,he⟩ := enclosures hq R
  let Γ := G + longCap q R + 1
  obtain ⟨B,C,hB,hC,hi⟩ := survival_balance Γ
  have hΓ : 1 ≤ Γ := by unfold Γ; omega
  have hp : 0 < penalty Γ := Real.exp_pos _
  let J := Γ*C + (Γ:ℝ)^2*(penalty Γ*A)
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨meanConstant Γ A B J V,by unfold meanConstant; positivity,?_⟩
  filter_upwards [hi,he,eventually_ge_atTop (2*q),eventually_ge_atTop (2*Γ+2)]
    with n hi' he' hn hsize
  intro r hr
  have hn' : 2 ≤ n := by omega
  have hn'' : 2 ≤ Fintype.card (Fin n) := by simpa
  have hs := many_edges hsize
  have hl : n ≤ Γ*n := Nat.le_mul_of_pos_left _ hΓ
  have hL : longCap q R * n ≤ Γ*n :=
    Nat.mul_le_mul_right _ (by unfold Γ; omega)
  obtain ⟨hD,hf,hg,hx⟩ := ht hn hr hl hL hs.le
  have hμ : meanAt q n r ≤ Γ*(n:ℝ) := by
    have hu := (he' r hr).upper
    rw [Fintype.card_fin] at hu
    have hG : (G:ℝ) ≤ Γ := by exact_mod_cast (show G ≤ Γ by unfold Γ; omega)
    linarith only [hu,Nat.cast_nonneg (α:=ℝ) n,
      mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg n)]
  have hW : simpleVar (Fin n) q r ≤ V*n :=
    (hv hn'' r (by simpa using hr)).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨h₁,h₂⟩ := simple_moments hs.le q r
  obtain ⟨H,h₀,hH,hI⟩ := hi' q hq r
  refine ⟨hD,normalize hn' hA hB hJ hV (mean_finite q n r).1 hμ
    (var_nn (Fin n) q r) hW hf (h₁.trans hg)
    (h₂.trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))) h₀ hH ?_⟩
  refine hI.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx hp.le) (sq_nonneg _))).trans_eq ?_)
  unfold J
  rw [Nat.cast_mul]
  field_simp

lemma sublinear
    (q : ℕ) [NeZero q] (hq : 3 ≤ q) {r : ℕ → ℕ}
    (hr : Tendsto (fun n => (r n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => drawMean q n (r n) - meanAt q n (r n)) atTop (𝓝 (threshold q 0 ^ 2)) := by
  obtain ⟨C,hC,hc⟩ := estimate q hq 1
  have ht : Tendsto (fun n => C/n + C * sqrt ((r n:ℝ)/n)) atTop (𝓝 0) := by
    simpa only [add_zero,Real.sqrt_zero,mul_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat C).add (hr.sqrt.const_mul C)
  refine ((mean_location hq le_rfl hr).pow 2).congr_dist
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht)
  filter_upwards [hc,eventually_budget hr (R:=1) (by norm_num)] with n hn hr'
  rw [dist_comm,Real.dist_eq,abs_le]
  have hh := (hn _ hr').2
  exact ⟨hh.1,hh.2.trans (le_add_of_nonneg_right (by positivity))⟩

end RepeatMean

/-- At sublinear budgets the limiting displacement is the squared critical density. -/
theorem sampling_mean : SamplingMean where
  estimate := RepeatMean.estimate
  limit := RepeatMean.sublinear

end SparseColours
