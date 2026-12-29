module

public import LateClique.TailLaw

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d r e j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}


lemma pair_upper (he : Target d E) (hd : 1 ≤ d) (U : EdgeSet k) (j : ℕ) :
    pairCount E U j ≤ pairCount E E j := by
  rw [pairCount,pairCount,inside_all he hd,he.all_active hd]
  have hc : insidePairs E U ⊆ fullSet k :=
    fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩
  gcongr
  exact subset_univ _

lemma children_increase (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E) (hu : U ⊆ E) :
    Monotone (fun j : ℕ => rising 0 j k * tailProb E U j) := by
  apply monotone_nat_of_le_succ
  intro j
  have hj : 1 ≤ j+1 := by omega
  have hp := pair_pos hj E E
  have ht := tail_pos he hu j
  have hb := outside_nonneg (j+1)
  have hr := rising_top hk hd he hj
  rw [Nat.add_sub_cancel] at hr
  rw [step_tail E U hj,Nat.add_sub_cancel]
  have ha : 0 ≤ ∑ p ∈ U, tailProb E (U.erase p) (j+1) := sum_nonneg fun p _ =>
    (tail_pos he ((erase_subset p U).trans hu) _).le
  have hq := div_le_div₀ (add_nonneg (mul_nonneg hb ht.le) ha)
    (le_add_of_nonneg_right ha) (pair_pos hj E U) (pair_upper he hd U (j+1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (rising_pos _ _ _).le)
  rw [← mul_div_assoc,← mul_assoc,hr]
  exact le_of_eq (by field_simp)

def source (E : EdgeSet k) (j : ℕ) :=
  rising 0 j k * ∑ p ∈ E, tailProb E (E.erase p) j

lemma source_pos (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E) (j : ℕ) : 0 < source E j :=
  mul_pos (rising_pos _ _ _) (sum_pos (fun p _ => tail_pos he (erase_subset p _) _)
    (he.nonempty hd hk))

lemma source_mono (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E) : Monotone (source E) := by
  intro i j hij
  rw [source,source,mul_sum,mul_sum]
  exact sum_le_sum fun p _ => children_increase hk hd he (erase_subset p E) hij

lemma source_strict {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    u/x < u / pairPoly (x+1) + u/(x+2) := by
  unfold pairPoly
  rw [add_sub_cancel_right]
  field_simp
  nlinarith

lemma lower_step (hk : 1 ≤ k) (hd : 1 ≤ d) (he : Target d E) (hj : J ≤ j) :
    scaled E j + source E J / (2*(j:ℝ)+k+1) <
      scaled E (j+1) + source E J / (2*((j+1:ℕ):ℝ)+k+1) := by
  rw [scaled_step hk hd he (show 1 ≤ j+1 by omega),Nat.add_sub_cancel]
  have h := div_le_div_of_nonneg_right
    (source_mono hk hd he (show J ≤ j+1 by omega)) (pair_pos (by omega : 1 ≤ j+1) E E).le
  have h1 := source_strict (by positivity : 0 < 2*(j:ℝ)+k+1) (source_pos hk hd he J)
  rw [top_pairs hk hd he] at h
  rw [top_pairs hk hd he]
  push_cast at h ⊢
  rw [show 2*((j:ℝ)+1)+k = 2*j+k+1+1 by ring] at h ⊢
  rw [show 2*(j:ℝ)+k+1+1+1 = 2*j+k+1+2 by ring]
  unfold source at *
  linarith

open Filter Topology

/-- A strict lower bound including the contribution from one internal transition. See `prop:correction`. -/
theorem tailLower {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E)
    {L : ℝ} (hL : Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j)
      Filter.atTop (nhds L)) (J : ℕ) :
    scaled E J + rising 0 J k * (∑ p ∈ E, tailProb E (E.erase p) J) /
      (2*(J:ℝ)+k+1) < 2^k * L := by
  have hs : Tendsto (scaled E) atTop (𝓝 (2^k * L)) := by
    apply ((rising_limit k).mul hL).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    unfold scaled
    field_simp
  have hb : Tendsto (fun j : ℕ => 2*(j:ℝ)+k+1) atTop atTop :=
    tendsto_atTop_mono (fun j => by
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) j])
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := hs.add (hb.const_div_atTop (source E J))
  rw [add_zero] at ht
  have hd1 : 1 ≤ d := by omega
  refine lt_of_lt_of_le (lower_step hk hd1 he (show J ≤ J from le_rfl)) ?_
  apply ge_of_tendsto ht
  apply eventually_atTop.mpr
  refine ⟨J+1,?_⟩
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (lower_step hk hd1 he (show J ≤ j by omega)).le

end LateClique
