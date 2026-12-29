module

public import LateClique.Enclosure

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d r e j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}


open Filter Topology

lemma rising_limit (k : ℕ) :
    Tendsto (fun j : ℕ => rising 0 j k / (j:ℝ)^k) atTop (𝓝 (2^k)) := by
  let f (i j : ℕ) : ℝ := ((2:ℕ)*(j:ℝ)+(0:ℕ)+i+1)/j
  have hi (i : ℕ) : Tendsto (f i) atTop (𝓝 2) := by
    have h := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((i:ℝ)+1)
    have h2 := tendsto_const_nhds (x := (2:ℝ)) (f := atTop (α := ℕ))
    have ht := h2.add h
    rw [mul_zero,add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    simp only [Function.comp_apply,f,Nat.cast_zero]
    field_simp
    push_cast
    ring
  have h := tendsto_finsetProd (f := f) (a := fun _ => (2:ℝ)) (range k) (fun i _ => hi i)
  simpa only [f,prod_div_distrib,prod_const,card_range,rising] using h

lemma limit_scaled (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    ∃ R : ℝ, (∀ j, scaled E j < R) ∧
      (∀ J : ℕ, 1 ≤ J → R ≤ scaled E J + tailError d J E J) ∧
      Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j) atTop (𝓝 (R/2^k)) := by
  have hbound : BddAbove (Set.range (scaled E)) :=
    ⟨scaled E 1 + tailError d 1 E 1, by
      rintro _ ⟨j,rfl⟩
      exact enclosing hk hd he le_rfl j⟩
  have hs := scaled_strict hk (by omega : 1 ≤ d) he
  refine ⟨⨆ j, scaled E j,fun j => (hs (Nat.lt_succ_self j)).trans_le
    (le_ciSup hbound (j+1)),fun J hJ => ciSup_le (enclosing hk hd he hJ),?_⟩
  have h := (tendsto_atTop_ciSup hs.monotone hbound).div (rising_limit k) (by positivity)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  have hr := rising_pos 0 j k
  simp only [Pi.div_apply,scaled]
  field_simp

/-- Convergence, positivity and rational error bounds for the terminal recurrence. See `prop:tail`. -/
theorem tailLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb E E j) Filter.atTop (nhds L) ∧
      (∀ J : ℕ, 1 ≤ J → scaled E J < 2^k * L ∧
        2^k * L ≤ scaled E J + tailError d J E J) ∧
      Filter.Tendsto (fun J => tailError d J E J) Filter.atTop (nhds 0) := by
  obtain ⟨R,hr,hJ,ht⟩ := limit_scaled hk hd he
  have hr0 : 0 < R := lt_trans (mul_pos (rising_pos _ _ _) (tail_pos he (Subset.refl E) 0))
    (hr 0)
  refine ⟨R/2^k,by positivity,ht,fun J hj => ?_,error_small hd he⟩
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
  exact ⟨hr J,hJ J hj⟩

/-- Strict factorial lower bound for the limiting clique constant. See `cor:clique`. -/
theorem cliqueLimit (d : ℕ) (hd : 3 ≤ d) :
    ∃ L : ℝ, ((d+1).factorial:ℝ) < 2^(d+1) * L ∧
      Filter.Tendsto (fun j : ℕ =>
        (j:ℝ)^(d+1) * tailProb (fullSet (d+1)) (fullSet (d+1)) j)
        Filter.atTop (nhds L) := by
  obtain ⟨R,hr,_,ht⟩ := limit_scaled (Nat.succ_pos d) hd (full_target d)
  refine ⟨R/2^(d+1),?_,ht⟩
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^(d+1) ≠ 0)]
  have h := hr 0
  rw [scaled,rising_start,start_full (Subset.refl _),mul_one] at h
  exact h

end LateClique
