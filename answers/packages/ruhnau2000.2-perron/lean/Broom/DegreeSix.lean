module

public import Broom.Derivative
public import Broom.Slope

@[expose] public section
open Finset
noncomputable section

namespace Broom

open Set Filter

private lemma rootGap {q : ℝ} (hq : 0 < q) (hu : q < 1) {j : ℕ} (hj : 2 ≤ j)
    (h : 5/(q+1/q) + pathRatio (q+1/q) j ≤ q+1/q) :
    2*q-1 ≤ (q^j)^2*q^2 := by
  by_cases ht : 2*q ≤ 1
  · exact (sub_nonpos.mpr ht).trans (by positivity)
  have e : (5/(q+1/q) + q - (q+1/q)) * (q*(1+q^2)) = 4*q^2-1 := by
    field_simp
    ring
  have bound : 4*q^2-1 ≤ (q - pathRatio (q+1/q) j) * (q*(1+q^2)) := by
    rw [← e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have d : 0 < 1-q^(2*j+2) := sub_pos.mpr (pow_lt_one₀ hq.le hu (by omega))
  have id : (q - pathRatio (q+1/q) j) * (q*(1+q^2)) =
      q^(2*j+2) * (1-q^4)/(1-q^(2*j+2)) := by
    rw [(pathClosed q hq hu j).1]
    field_simp
    ring
  rw [id] at bound
  have p := pow_le_pow_of_le_one hq.le hu.le (show 4 ≤ 2*j+2 by omega)
  have t : 4*q^2-1 ≤ q^(2*j+2) := by
    refine bound.trans ((div_le_iff₀ d).mpr ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [pow_add, Nat.mul_comm 2, pow_mul] at t
  nlinarith

lemma positiveDerivative {j : ℕ} (hj : 2 ≤ j) {x : ℝ} (hx : 62/25 ≤ x)
    (h : 5/x + pathRatio x j ≤ x) : 0 < deriv (pathCost j) x := by
  obtain ⟨q, hq, hu, rfl⟩ := rayParameter (show 2 < x by linarith)
  have bound : q ≤ 51/100 := by
    by_contra! hd
    have k := rayOrder (show (0 : ℝ) < 51/100 by norm_num) hd.le hu
    linarith
  apply slope q (q^j) (j+1) _ hq bound (pow_pos hq j)
    (pow_le_pow_of_le_one hq.le hu.le hj) _ (rootGap hq hu hj h)
  · have d := pathDerivative q hq hu j (by omega)
    rw [pow_add, ← mul_assoc] at d
    exact d
  · have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    linarith

/-- The finite cost is strictly increasing from the root onward. See `lem:six`. -/
theorem feasibleIncreasing (j : ℕ) (hj : 2 ≤ j) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ j) :
    StrictMonoOn (pathCost j) (Set.Ici μ) := by
  have b := (rootBounds hj hm he).1
  apply strictMonoOn_of_deriv_pos (convex_Ici μ)
  · intro x hx
    exact (costDifferentiable (hm.trans hx) j).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    exact positiveDerivative hj (b.trans hx).le ((rootOrder hm hx.le j).trans
      (he.symm.le.trans hx.le))

/-- Degree six in the normalized forest model, including the spectral parameter
forced by equality. See `lem:six`. -/
theorem degreeSixBound (j : ℕ) (hj : 2 ≤ j) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ j) (x s : ℝ) (hx : 2 ≤ x)
    (F : Forest x 1 6 (j-1) x s) :
    pathCost j μ ≤ 1+x+s ∧ (pathCost j μ = 1+x+s → x = μ) := by
  have h := (rootCosts x hx x s 5 (j-1) F).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
  norm_num at h
  have hμ : μ ≤ x := by
    by_contra! lt
    linarith [rootOrder hx lt.le j]
  have h5 : Real.sqrt 5 ≤ x := by
    have b := (rootBounds hj hm he).1
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  have hs := strongRootCosts x h5 x s 5 (j-1) F
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hs
  have d : pathCost j x ≤ 1+x+s := add_le_add_right hs _
  have inc := feasibleIncreasing j hj μ hm he
  have a : μ ∈ Ici μ := le_rfl
  refine ⟨(inc.monotoneOn a hμ hμ).trans d, ?_⟩
  intro eq
  exact inc.injOn hμ a (le_antisymm (d.trans eq.symm.le) (inc.monotoneOn a hμ hμ))


private lemma deepBelowRay {q : ℝ} (hq : 0 < q) (hu : q < 1) (j : ℕ) :
    pathDeep (q+1/q) j < q^2/(1-q) := by
  have p : 0 < 1-q := sub_pos.mpr hu
  have pos : 0 < q/(1-q) := by positivity
  have mh : ∀ i, pathMass (q+1/q) i < q/(1-q) := by
    intro i
    induction i with
    | zero => exact pos
    | succ i ih =>
      rw [pathMass]
      calc
        _ < q * (1+q/(1-q)) :=
          mul_lt_mul_of_pos' (ratioBelowRay hq hu _) (by linarith)
            (by linarith [massNonneg (rayX hq hu).le i]) hq
        _ = q/(1-q) := by field_simp; ring
  cases j with
  | zero =>
    rw [pathDeep, pathMass, pathRatio, sub_zero]
    positivity
  | succ j =>
    rw [deepSucc]
    calc
      _ ≤ q * pathMass (q+1/q) j :=
        mul_le_mul_of_nonneg_right (ratioBelowRay hq hu _).le (massNonneg (rayX hq hu).le _)
      _ < q * (q/(1-q)) := mul_lt_mul_of_pos_left (mh j) hq
      _ = q^2/(1-q) := by ring

/-- Comparison with the endpoint and the limiting profile. See `lem:convergence`. -/
theorem degreeSixUpper (j : ℕ) (hj : 2 ≤ j) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ j) :
    pathCost j μ < pathCost j (5/2) ∧ pathCost j (5/2) < 4 := by
  have up := (rootBounds hj hm he).2
  refine ⟨feasibleIncreasing j hj μ hm he le_rfl up.le up, ?_⟩
  have p := deepBelowRay (show (0 : ℝ) < 1/2 by norm_num) (by norm_num) j
  have c := limitCost (1/2) (by norm_num) (by norm_num)
  rw [show (1/2 : ℝ) + 1/(1/2) = 5/2 by norm_num] at p c
  rw [pathCost]
  linarith

/-- The degree-six roots and normalized centralities converge by comparison
at the fixed endpoint. See `lem:convergence`. -/
theorem degreeSixLimit (μ : ℕ → ℝ)
    (hμ : ∀ j : ℕ, 2 ≤ j → 2 ≤ μ j ∧ μ j = 5/μ j + pathRatio (μ j) j) :
    Filter.Tendsto μ Filter.atTop (nhds (5/2)) ∧
    Filter.Tendsto (fun j => 1 / pathCost j (μ j)) Filter.atTop (nhds (1/4)) := by
  obtain ⟨r, d⟩ := pathLimit (1/2) (by norm_num) (by norm_num)
  rw [show (1/2 : ℝ) + 1/(1/2) = 5/2 by norm_num] at r d
  rw [show (1/2 : ℝ)^2/(1-1/2) = 1/2 by norm_num] at d
  have up : ∀ᶠ j in atTop, μ j ≤ 5/2 := by
    filter_upwards [eventually_ge_atTop 2] with j hj
    exact (rootBounds hj (hμ j hj).1 (hμ j hj).2).2.le
  have low : ∀ᶠ j in atTop, 2 + pathRatio (5/2) j ≤ μ j := by
    filter_upwards [eventually_ge_atTop 2, up] with j hj h
    obtain ⟨hm, he⟩ := hμ j hj
    have e := rootOrder hm h j
    linarith
  have lr : Tendsto (fun j => 2 + pathRatio (5/2) j) atTop (nhds (5/2)) := by
    convert r.const_add 2 using 2
    norm_num
  have tμ := tendsto_of_tendsto_of_tendsto_of_le_of_le' lr tendsto_const_nhds low up
  have tc : Tendsto (fun j => pathCost j (μ j)) atTop (nhds 4) := by
    have l : Tendsto (fun j => 1+μ j+pathDeep (5/2) j) atTop (nhds 4) := by
      convert (tμ.const_add 1).add d using 2
      norm_num
    have u : Tendsto (fun j => pathCost j (5/2)) atTop (nhds 4) := by
      unfold pathCost
      convert d.const_add (1+5/2) using 2
      norm_num
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    · filter_upwards [eventually_ge_atTop 2, up] with j hj h
      exact add_le_add_right ((pathAntitone j).2.2 (hμ j hj).1
        (show (2 : ℝ) ≤ 5/2 by norm_num) h) _
    · filter_upwards [eventually_ge_atTop 2] with j hj
      exact (degreeSixUpper j hj (μ j) (hμ j hj).1 (hμ j hj).2).1.le
  exact ⟨tμ, (tendsto_const_nhds (x := (1 : ℝ))).div tc (by norm_num)⟩

end Broom
