module

public import CliqueSubdivisions.MarginalGraph
public import CliqueSubdivisions.Orthants

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace Marginal

open Histogram

variable {D n R : ℕ}

private lemma atom_tail (a : ℝ) (b : ℕ) :
    HasSum (fun k => if b ≤ k then poissonAtom a k else 0) (tail a b) := by
  have h : HasSum (fun k => ∑ i ∈ range b, if i = k then poissonAtom a i else 0)
      (∑ i ∈ range b, poissonAtom a i) :=
    hasSum_sum fun i _ => hasSum_ite_eq' i (poissonAtom a i)
  apply ((atom_sum a).sub h).congr_fun
  intro k
  by_cases hb : b ≤ k
  · simp [hb, not_lt.mpr hb]
  simp [hb, not_le.mp hb]

private lemma vector_tail (a : Fin R → ℝ) (j : Fin R) (b : ℕ) :
    HasSum (fun x => if b ≤ x j then poissonVector a x else 0) (tail (a j) b) := by
  let f (i : Fin R) (k : ℕ) := if i = j ∧ ¬ b ≤ k then 0 else poissonAtom (a i) k
  let v (i : Fin R) := if i = j then tail (a i) b else 1
  have hs (i : Fin R) : HasSum (f i) (v i) := by
    by_cases hi : i = j
    · subst i
      simpa only [f, v, eq_self, true_and, ite_not, ite_true] using atom_tail (a j) b
    simpa [f, v, hi] using atom_sum (a i)
  have h := product_sum f v hs
  have hv : ∏ i, v i = tail (a j) b := by simp [v]
  rw [hv] at h
  apply h.congr_fun
  intro x
  by_cases hx : b ≤ x j
  · rw [ite_eq_left hx, poissonVector]
    apply prod_congr rfl
    intro i _
    by_cases hi : i = j <;> simp [f, hi, hx]
  rw [ite_eq_right hx]
  exact (prod_eq_zero (mem_univ j) (by simp [f, hx])).symm

private lemma extended_tail (a : Fin R → ℝ) (j : Fin R) (b : ℕ)
    (E : (ℕ → ℕ) → Prop) (hE : ∀ y, BoundedBy R y → (E y ↔ b ≤ y j.val)) :
    HasSum (fun y => if E y then extendMass (poissonVector a) y else 0)
      (tail (a j) b) := by
  apply (extend_sum_mass (vector_tail a j b)).congr_fun
  intro y
  by_cases h : BoundedBy R y
  · by_cases hy : b ≤ y j.val <;> simp [extendMass, h, hE y h, truncate, hy]
  simp [extendMass, h]

/-- The expected count above D controls the cost of discarding those coordinates. -/
private lemma upper_rate (n : ℕ) (hD : 4 ≤ D) {ζ : ℝ} (hz : 0 < ζ) (hz' : ζ ≤ 1/2) :
    (∑' i, degreeRates n ζ i) - (∑ i ∈ range (D-3), degreeRates n ζ i) ≤
      ((n:ℝ) * ζ^D * ζ) * 2 := by
  have ht : HasSum (fun i => degreeRates n ζ (i+(D-3)))
      ((∑' i, degreeRates n ζ i) - ∑ i ∈ range (D-3), degreeRates n ζ i) :=
    (hasSum_nat_add_iff (D-3)).mpr (by rw [sub_add_cancel]; exact (degree_summable n ζ).hasSum)
  have hg : HasSum (fun i : ℕ => (1/2 : ℝ)^i) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  apply hasSum_le _ ht (hg.mul_left _)
  intro i
  have h : degreeRates n ζ (i+(D-3)) ≤ n * ζ^4 * ζ^(i+(D-3)) :=
    exact_bound n hz ⟨_, Nat.lt_succ_self _⟩
  refine h.trans ?_
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hz' i) (by positivity))
  rw [mul_assoc, ← pow_add, show 4 + (i + (D - 3)) = D + 1 + i by omega, pow_add, pow_succ]
  ring

private lemma lower_event (hD : 4 ≤ D) (b : ℕ) (S : EdgeSet n) :
    b ≤ coreCounts S (D-4) → hubs D b S := by
  intro hb
  refine hb.trans (card_le_card ?_)
  intro v hv
  obtain ⟨h,he⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h, by omega⟩

private lemma upper_event (hD : 4 ≤ D) (b : ℕ) (S : EdgeSet n) :
    hubs D b S → b ≤ coreCounts S (D-4) ∨ ¬ BoundedBy (D-3) (coreCounts S) := by
  intro hb
  apply or_iff_not_imp_right.mpr
  intro hn
  have hzero := not_not.mp hn
  refine le_trans hb (card_le_card ?_)
  intro v hv
  obtain ⟨h,he⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨h, ?_⟩
  let d := (nbr (host S) (core (host S)) v).card
  change D ≤ d at he
  change d = D - 4 + 4
  by_contra hne
  have hpos : 0 < coreCounts S (d-4) :=
    card_pos.mpr ⟨v, mem_filter.mpr ⟨h, by change d = d-4+4; omega⟩⟩
  exact hpos.ne' (hzero _ (by omega))

lemma supply_error (hD : 4 ≤ D) (b : ℕ) (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S)
    {ζ : ℝ} (hz : 0 < ζ) (hz' : ζ ≤ 1/2) :
    |prob w (hubs D b) - tail (degreeRates n ζ (D-4)) b| ≤
      2 * (variation (graphMass w) (poissonSequence (degreeRates n ζ)) +
        ((n:ℝ) * ζ^D * ζ) * 2) := by
  let a := degreeRates n ζ
  let v (i : Fin (D-3)) := a i.val
  let j : Fin (D-3) := ⟨D-4, by omega⟩
  let A (y : ℕ → ℕ) := b ≤ y j.val
  let B (y : ℕ → ℕ) := A y ∨ ¬ BoundedBy (D-3) y
  let p := extendMass (poissonVector v)
  have hp : Summable p := (extend_sum_mass (vector_sum v)).summable
  have h₁ := degree_nonneg n hz
  have h₂ := degree_summable n ζ
  have htv : variation (graphMass w) p ≤ variation (graphMass w) (poissonSequence a)
      + ((n:ℝ) * ζ^D * ζ) * 2 := by
    refine (variation_triangle (graph_sum w).summable (sequence_sum h₁ h₂).summable hp).trans
      (add_le_add_right ?_ _)
    rw [show variation (poissonSequence a) p = variation p (poissonSequence a) by
      simp only [variation, abs_sub_comm]]
    exact (variation_sequence h₁ h₂ _).trans (upper_rate n hD hz hz')
  have ha := abs_le.mp (event_bound w A hp (extended_tail v j b A (fun _ _ => Iff.rfl)))
  have hb := abs_le.mp (event_bound w B hp (extended_tail v j b B
    (fun y hy => by simp [B, A, hy])))
  refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (mul_le_mul_of_nonneg_left htv (by norm_num))
  · exact ha.1.trans ((sub_le_sub_iff_right _).mpr (prob_mono hw (lower_event hD b)))
  exact ((sub_le_sub_iff_right _).mpr (prob_mono hw (upper_event hD b))).trans hb.2

end Marginal

theorem supply_from_histogram (D b : ℕ) (hD : 4 ≤ D) (t : ℝ) (ht : 0 < t)
    (w : ∀ n, EdgeSet n → ℝ) (ζ : ℕ → ℝ) (hw : ∀ n S, 0 ≤ w n S)
    (hζ : ∀ᶠ n in atTop, 0 < ζ n) (hzeta : Tendsto ζ atTop (𝓝 0))
    (hDmean : Tendsto (fun n : ℕ => (n:ℝ) * ζ n ^ D) atTop (𝓝 ((2*t)^D)))
    (hhist : Tendsto (fun n => variation (graphMass (w n))
      (poissonSequence (degreeRates n (ζ n)))) atTop (𝓝 0)) :
    Tendsto (fun n => prob (w n) (hubs D b)) atTop (𝓝 (tail (intensity D t) b)) := by
  have hr : Tendsto (fun n => degreeRates n (ζ n) (D-4)) atTop (𝓝 (intensity D t)) := by
    have h := (hDmean.mul hzeta.neg.rexp).div_const (D.factorial:ℝ)
    rw [neg_zero, Real.exp_zero, mul_one] at h
    rw [intensity, max_eq_left ht.le]
    apply h.congr'
    filter_upwards with n
    rw [degreeRates, poissonAtom, show D - 4 + 4 = D by omega]
    ring
  have ht' : Tendsto (fun n => tail (degreeRates n (ζ n) (D-4)) b)
      atTop (𝓝 (tail (intensity D t) b)) := by
    have hc : Continuous (fun a => tail a b) := by unfold tail; fun_prop
    exact (hc.tendsto _).comp hr
  have he := (hhist.add ((hDmean.mul hzeta).mul_const 2)).const_mul 2
  rw [mul_zero, zero_mul, add_zero, mul_zero] at he
  have hl := ht'.sub he
  have hu := ht'.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have h : ∀ᶠ n in atTop, |prob (w n) (hubs D b) - tail (degreeRates n (ζ n) (D-4)) b| ≤
      2 * (variation (graphMass (w n)) (poissonSequence (degreeRates n (ζ n))) +
        ((n:ℝ) * ζ n ^ D * ζ n) * 2) := by
    filter_upwards [hζ, hzeta.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hz hz'
    exact Marginal.supply_error hD b (w n) (hw n) hz hz'.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h] with n hn
    linarith only [(abs_le.mp hn).1]
  filter_upwards [h] with n hn
  linarith only [(abs_le.mp hn).2]

end

end CliqueSubdivisions
