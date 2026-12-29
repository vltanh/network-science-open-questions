module

public import LateClique.RankSource
public import Mathlib.Analysis.PSeries

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}

open Filter Topology

lemma normalizer_agrees (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) {L : ℝ}
    (hL : Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j) atTop (𝓝 L)) :
    normalizer E = 2^k * L := by
  apply tendsto_nhds_unique (normalizer_limit hk hd he)
  apply ((rising_limit k).mul hL).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  unfold scaled
  field_simp

lemma rank_lower (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (j : ℕ) :
    source E j / (2*(j:ℝ)+k+1) < normalizer E - scaled E j := by
  obtain ⟨L,_,hL,_⟩ := tailLaw hk hd E he
  rw [normalizer_agrees hk hd he hL,lt_sub_iff_add_lt']
  exact tailLower hk hd E he hL j

lemma source_above {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    u / pairPoly (x+2) + u/(x+2) < u/x := by
  unfold pairPoly
  rw [show x+2-1 = x+1 by ring]
  field_simp
  nlinarith

lemma rank_upper (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E)
    {S : ℝ} (hs : 0 < S) (hb : ∀ j, source E j ≤ S) (J : ℕ) :
    normalizer E - scaled E J ≤ S / (2*(J:ℝ)+k) := by
  have hstep (j : ℕ) :
      scaled E (j+1) + S / (2*((j+1:ℕ):ℝ)+k) ≤ scaled E j + S / (2*(j:ℝ)+k) := by
    have hj : 1 ≤ j+1 := by omega
    have hd' : 1 ≤ d := by omega
    rw [scaled_step hk hd' he hj,Nat.add_sub_cancel,add_assoc]
    apply add_le_add_right
    apply le_trans (add_le_add_left (div_le_div_of_nonneg_right (hb (j+1))
      (pair_pos hj E E).le) _)
    rw [top_pairs hk hd' he]
    push_cast
    rw [show 2*((j:ℝ)+1)+k = 2*j+k+2 by ring]
    exact (source_above (by positivity) hs).le
  rw [sub_le_iff_le_add',normalizer]
  apply ciSup_le
  intro j
  rcases le_total j J with h|h
  · exact ((scaled_strict hk (by omega) he).monotone h).trans
      (le_add_of_nonneg_right (by positivity))
  apply le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ S / (2*(j:ℝ)+k)))
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (hstep j).trans ih

lemma weighted_rank_limit {Q : ℕ → ℝ} {S : ℝ} (hq : Tendsto Q atTop (𝓝 S)) (a R : ℝ) :
    Tendsto (fun j : ℕ => (j:ℝ) * (Q j / (2*(j:ℝ)+a) / R)) atTop (𝓝 (S / (2*R))) := by
  have h := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop a).const_add 2
  rw [add_zero] at h
  rw [← div_div]
  apply ((hq.div h (by norm_num)).div_const R).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [Pi.div_apply,← mul_div_assoc,← mul_div_assoc,mul_comm (j:ℝ),← div_div_eq_mul_div,
    add_div,mul_div_cancel_right₀ _ hj'.ne']

lemma rank_limit (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) {S : ℝ}
    (hs : 0 < S) (ht : Tendsto (source E) atTop (𝓝 S)) (hb : ∀ j, source E j ≤ S) :
    Tendsto (fun j : ℕ => (j:ℝ) * (1 - scaled E j / normalizer E)) atTop
      (𝓝 (S / (2*normalizer E))) := by
  have hn := normalizer_pos hk hd he
  have hi (j : ℕ) : 1 - scaled E j / normalizer E =
      (normalizer E - scaled E j) / normalizer E := by rw [sub_div,div_self hn.ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (weighted_rank_limit ht (k+1) (normalizer E))
    (weighted_rank_limit (tendsto_const_nhds (x:=S)) k (normalizer E))
  · intro j
    dsimp only
    rw [hi,← add_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (rank_lower hk hd he j).le hn.le) (by positivity)
  intro j
  dsimp only
  rw [hi]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (rank_upper hk hd he hs hb j) hn.le) (by positivity)

lemma rank_diverges (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    Tendsto (fun r : ℕ => ∑ j ∈ range r, (1 - scaled E j / normalizer E)) atTop atTop := by
  have hn := normalizer_pos hk hd he
  have hs := source_pos hk (by omega) he 0
  apply tendsto_atTop_mono _
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
      (by positivity : 0 < source E 0 / (k+2:ℝ) / normalizer E))
  intro r
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [show 1 - scaled E j / normalizer E =
      (normalizer E - scaled E j) / normalizer E by rw [sub_div,div_self hn.ne'],
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hn.le
  apply le_trans _ (rank_lower hk hd he j).le
  rw [← mul_div_assoc,mul_one,div_div]
  exact div_le_div₀ (source_pos hk (by omega) he j).le (source_mono hk (by omega) he (Nat.zero_le j)) (by positivity)
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) j])

/-- The first insertion rank has a reciprocal tail with an explicit positive constant. See `prop:rank`. -/
theorem rankTail {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    ∃ S : ℝ, 0 < S ∧
      Filter.Tendsto (fun j : ℕ => rising 0 j k * ∑ p ∈ E, tailProb E (E.erase p) j)
        Filter.atTop (nhds S) ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ) * (1 - scaled E j / normalizer E))
        Filter.atTop (nhds (S / (2 * normalizer E))) ∧
      Filter.Tendsto (fun r : ℕ => ∑ j ∈ range r, (1 - scaled E j / normalizer E))
        Filter.atTop Filter.atTop := by
  obtain ⟨S,hs,ht,hb⟩ := source_limit hk hd he
  exact ⟨S,hs,ht,rank_limit hk hd he hs ht hb,rank_diverges hk hd he⟩

end LateClique
