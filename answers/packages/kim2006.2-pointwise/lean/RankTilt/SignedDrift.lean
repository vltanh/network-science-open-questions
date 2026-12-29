module

public import RankTilt.LiveMoments

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m D t : ℕ} {H : V → Finset V}
variable {a b C : ℝ} {e i f j : V} {U S : Finset V}
variable {g : (Fin m ≃ V) → ℝ}

omit [Fintype V] in
private theorem cost_square (π : Fin m ≃ V) (hv : S.card ≤ 5) :
    (∑ v ∈ S, rankCost π v) * (1 + ∑ v ∈ S, rankCost π v) ≤
      10 * (1 + ∑ v ∈ S, rankCost π v ^ 2) := by
  have hc : (S.card:ℝ) ≤ 5 := by exact_mod_cast hv
  have hh := (sum_square_card S (rankCost π)).trans
    (mul_le_mul_of_nonneg_right hc (show 0 ≤ ∑ v ∈ S, rankCost π v ^ 2 by positivity))
  nlinarith [sq_nonneg ((∑ v ∈ S, rankCost π v) - 1/2)]

variable [Nonempty (Fin m ≃ V)]

private theorem kernel_comparison (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hs : FreeSwaps U e i f j) (hv : S.card ≤ 5)
    (hS : moving e i f j ⊆ S) (hg : rankSupport S g) :
    let F := pairExponent m H a
    let Y := fun π => g π * rankKernel e i f j π
    |mean F b Y - mean F 0 Y| ≤
      1000 * a * D * mean F b (fun π => |g π| * (1 + ∑ v ∈ S, rankCost π v ^ 2)) := by
  let F := pairExponent m H a
  have he := hS (show e ∈ moving e i f j by simp [moving])
  have hi := hS (show i ∈ moving e i f j by simp [moving])
  have hf := hS (show f ∈ moving e i f j by simp [moving])
  have hj := hS (show j ∈ moving e i f j by simp [moving])
  have ht := hg.mul (support_kernel he hi hf hj)
  have ha := hr.2.2.1
  apply (localComparison h hr hb S (by omega) _ ht).trans
  rw [← mean_scale,← mean_scale]
  refine mean_mono F b (fun π => ?_)
  rw [abs_mul]
  have hL := cost_square π hv
  have hp : 0 ≤ 1 + ∑ v ∈ S, rankCost π v :=
    add_nonneg zero_le_one (sum_nonneg (fun v _ => cost_nonneg π v))
  have hx := (mul_le_mul_of_nonneg_right (kernel_rank_bound hs he hi π) hp).trans hL
  linear_combination (100*a*D*|g π|) * hx

theorem pairVariance_lower (m D : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a^2 * D ≤ pairVariance m D a :=
  le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (pairNoise_nonneg _ _ ha)))

omit [Fintype V] in
theorem multiplied_sign (hb : b ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a)
    (H : V → Finset V) (e i f j : V) :
    |b*a*crossSign H e i f j| ≤ 2*a := by
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg ha,mul_comm 2]
  exact mul_le_mul (mul_le_of_le_one_left ha hb.2) (cross_bound _ _ _ _ _) (abs_nonneg _) ha

/-- The pair exponent gives a signed kernel expectation under the uniform order. -/
theorem signed_drift (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ≤ m)
    (hg : rankSupport U g) (hu : U.card ≤ 1) (hs : FreeSwaps U e i f j)
    (henv : Envelope (pairExponent m H a) b t C g) :
    let F := pairExponent m H a
    let B := fun π => g π * signedTest e i f j t π
    |mean F b B + (b*a*crossSign H e i f j)/4 *
        mean F 0 (fun π => B π * rankKernel e i f j π)| ≤
      100000000000 * pairVariance m D a * ((t:ℝ)/m)^2 * C * costScale m t := by
  let F := pairExponent m H a
  let B := fun π => g π * signedTest e i f j t π
  let S := U ∪ moving e i f j
  let R := oscillation (m:=m) H a S
  let Y := fun π => B π * rankKernel e i f j π
  let L := fun π : Fin m ≃ V => ∑ v ∈ S, rankCost π v ^ 2
  let M := mean F b (fun π => |B π| * (1 + L π))
  let K := pairVariance m D a
  let u := b*a*crossSign H e i f j
  have ha := hr.2.2.1
  have hk : 0 ≤ K := pairVariance_nonneg _ _ ha
  have hc := henv.nonneg
  have hT := costScale_nonneg m t
  have hp : 0 ≤ M := mean_nonneg (fun π => by unfold L; positivity)
  have hS : moving e i f j ⊆ S := subset_union_right
  have hd : S.card ≤ 5 :=
    (card_union_le _ _).trans (Nat.add_le_add hu (moving_size _ _ _ _))
  have hB : rankSupport S B :=
    (hg.mono subset_union_left).mul (support_test _ (hS (by simp [moving]))
      (hS (by simp [moving])) (hS (by simp [moving])) (hS (by simp [moving])))
  have hM : M ≤ 61 * (144 * ((t:ℝ)/m)^2*C) * costScale m t :=
    (envelope_test henv h hr hb (by omega) ht hg hs).total hd
  have hR : mean F b (fun π => |B π| * R π ^ 2) ≤ 3000000 * K * M := by
    apply (pairSensitivityMoment h hr hb _ hd _ hB.abs (fun π => abs_nonneg _)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mean_mono F b (fun π => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (abs_nonneg _))
  have hr' (σ : Equiv.Perm V) (hσ : ∀ v, v ∉ moving e i f j → σ v = v)
      (π : Fin m ≃ V) : R (relabel m σ π) = R π ∧ |F (relabel m σ π) - F π| ≤ R π :=
    pairSensitivity h ha _ σ (fun i hi => hσ i (fun h => hi (hS h))) π
  have hX : |4*mean F b B + u*mean F b Y| ≤ 6 * (3000000 * K * M) :=
    (signed_exchange h hb hs g R hg hr' t).trans (mul_le_mul_of_nonneg_left hR (by norm_num))
  have hY : |u*(mean F b Y - mean F 0 Y)| ≤ 2000*K*M := by
    rw [abs_mul]
    apply (mul_le_mul (multiplied_sign hb ha H e i f j)
      (kernel_comparison h hr hb hs hd hS hB) (abs_nonneg _) (by positivity)).trans
    change 2*a*(1000*a*D*M) ≤ _
    linear_combination (2000*M) * pairVariance_lower m D ha
  have hZ : |4*(mean F b B + u/4 * mean F 0 Y)| ≤ 18002000*K*M := by
    rw [show 4*(mean F b B + u/4 * mean F 0 Y) =
      4*mean F b B + u*mean F b Y - u*(mean F b Y - mean F 0 Y) by ring]
    exact (abs_sub _ _).trans ((add_le_add hX hY).trans_eq (by ring))
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)] at hZ
  change |mean F b B + u/4 * mean F 0 Y| ≤ 100000000000 * K * _ * C * _
  have hx := mul_le_mul_of_nonneg_left hM (show 0 ≤ 18002000*K by positivity)
  linarith [show 0 ≤ K * ((t:ℝ)/m)^2 * C * costScale m t by positivity]


end RankTilt
