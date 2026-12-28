module

public import DeficiencyTime.Volumes

@[expose] public section
open Finset Function Filter Topology
open scoped Classical
noncomputable section

namespace DeficiencyTime


/-- A uniform geometric bound on the error of the branch recursion. See `lem:depth`. -/
theorem depth (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) :
    q ≤ arm q n ∧ arm q n ≤ 1 ∧ arm q n - q ≤ (2*(1-q)/(2-q))^n := by
  have hd : 0 < 2-q := by linarith
  induction n with
  | zero => simp [arm, hu, hq]
  | succ n ih =>
    obtain ⟨hl,hr,he⟩ := ih
    have hfac : arm q (n+1) - q = (arm q n - q) * ((2-arm q n-q)/(2-q)) := by
      rw [arm]
      field_simp
      ring
    have hp : 0 ≤ (2-arm q n-q)/(2-q) := div_nonneg (by linarith) hd.le
    refine ⟨sub_nonneg.mp (hfac.symm ▸ mul_nonneg (sub_nonneg.mpr hl) hp), ?_, ?_⟩
    · rw [arm, div_le_iff₀ hd]
      nlinarith [sq_nonneg (1-arm q n)]
    · rw [hfac, pow_succ]
      exact mul_le_mul he (div_le_div_of_nonneg_right (by linarith) hd.le)
        hp ((sub_nonneg.mpr hl).trans he)

/-- The survival of all four branches has limit the fourth power of the time fraction. See `thm:survive`. -/
theorem survive (q : ℝ) (hq : 0 < q) (hu : q ≤ 1) :
    Tendsto (fun n => arm q n ^ 4) atTop (𝓝 (q^4)) := by
  have hd : 0 < 2-q := by linarith
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2*(1-q)/(2-q) from div_nonneg (by linarith) hd.le)
    (show 2*(1-q)/(2-q) < 1 from (div_lt_iff₀ hd).mpr (by linarith))
  have he : Tendsto (arm q) atTop (𝓝 q) := by
    have hr := hl.add_const q
    rw [zero_add] at hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun n => (depth q hq.le hu n).1)
      (fun n => sub_le_iff_le_add.mp (depth q hq.le hu n).2.2)
  exact he.pow 4

/-- Marginal capped differences control all lower rectangles in a monotone coupling. See `thm:rectangle`. -/
theorem rectangle {Ω I : Type} [Fintype Ω] [Fintype I] (p : Ω → ℝ)
    (x y : Ω → I → ℕ) (a : I → ℕ)
    (hp : ∀ h, 0 ≤ p h) (hxy : ∀ h i, x h i ≤ y h i) :
    0 ≤ ∑ h, p h * (below (x h) a - below (y h) a) ∧
    (∑ h, p h * (below (x h) a - below (y h) a)) ≤
      ∑ i, ((∑ h, p h * cap (a i) (y h i)) - ∑ h, p h * cap (a i) (x h i)) := by
  have hc (h : Ω) (i : I) : 0 ≤ cap (a i) (y h i) - cap (a i) (x h i) := by
    apply sub_nonneg.mpr
    unfold cap
    exact_mod_cast min_le_min_right (a i + 1) (hxy h i)
  have hb (h : Ω) :
      0 ≤ below (x h) a - below (y h) a ∧
      below (x h) a - below (y h) a ≤ ∑ i, (cap (a i) (y h i) - cap (a i) (x h i)) := by
    have hnon := sum_nonneg (s := univ) fun i _ => hc h i
    unfold below
    by_cases hy : ∀ i, y h i ≤ a i
    · have hx (i : I) := (hxy h i).trans (hy i)
      rw [ite_eq_left hx, ite_eq_left hy, sub_self]
      exact ⟨le_rfl, hnon⟩
    rw [ite_eq_right hy]
    by_cases hx : ∀ i, x h i ≤ a i
    · rw [ite_eq_left hx, sub_zero]
      obtain ⟨i, hi⟩ := not_forall.mp hy
      refine ⟨zero_le_one, le_trans ?_ (single_le_sum (fun j _ => hc h j) (mem_univ i))⟩
      rw [le_sub_iff_add_le]
      unfold cap
      have hxi := hx i
      exact_mod_cast (show 1 + min (x h i) (a i+1) ≤ min (y h i) (a i+1) by omega)
    · rw [ite_eq_right hx, sub_self]
      exact ⟨le_rfl, hnon⟩
  refine ⟨sum_nonneg fun h _ => mul_nonneg (hp h) (hb h).1, ?_⟩
  simp_rw [← sum_sub_distrib, ← mul_sub]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun h _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hb h).2 (hp h)

end DeficiencyTime
