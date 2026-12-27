module

public import TreeCounts.Rounding

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ} {d : V → ℕ}

/-- Positive degrees strictly below half the total. -/
structure Interior (d : V → ℕ) : Prop where
  positive : ∀ i, 0 < d i
  even : Even (∑ i, d i)
  strict : ∀ i, 2 * d i < ∑ j, d j

noncomputable def smaller (a t : ℝ) :=
  2 * a * t / (1 + Real.sqrt (1 - 4*a*t*(1-t)))

lemma smaller_cont (a : ℝ) : Continuous (smaller a) := by
  unfold smaller
  have hf : Continuous (fun x : ℝ => 2 * a * x) := continuous_const.mul continuous_id
  have hg : Continuous (fun t : ℝ => 1 + Real.sqrt (1 - 4*a*t*(1-t))) :=
    continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id))))
  exact hf.div hg (fun t => by change (1+Real.sqrt _ : ℝ) ≠ 0; positivity)

lemma smaller_root {a t : ℝ} (ha : a ≤ 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ((1-t) * smaller a t) * (1 - (1-t) * smaller a t) = a*t*(1-t) := by
  let u := Real.sqrt (1 - 4*a*t*(1-t))
  have hu : u ^ 2 = 1 - 4*a*t*(1-t) := by
    apply Real.sq_sqrt
    nlinarith [sq_nonneg (2*t-1),
      mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le))]
  have h1 : 0 < 1 + u := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
  have he : (1-t) * smaller a t = (1-u)/2 := by
    change (1-t) * (2*a*t / (1+u)) = _
    field_simp
    linarith
  rw [he]
  nlinarith

lemma centre_fraction (hd : Interior d) (h : V) :
    ∃ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 ∧
      ∑ i ∈ univ.erase h, smaller ((d i : ℝ) / d h) t = 1 := by
  let f (t : ℝ) := ∑ i ∈ univ.erase h, smaller ((d i : ℝ) / d h) t
  have hc : Continuous f := continuous_finsetSum _ (fun _ _ => smaller_cont _)
  have h0 : f 0 < 1 := by simp [f,smaller]
  have ht : 1 < f 1 := by
    have he (a : ℝ) : smaller a 1 = a := by simp [smaller]; ring
    have hp : (0 : ℝ) < d h := by exact_mod_cast hd.positive h
    simp only [f,he,← sum_div]
    rw [lt_div_iff₀ hp,one_mul,sum_erase_eq_sub (mem_univ h),← Nat.cast_sum]
    have hs : 2 * (d h : ℝ) < (∑ i, d i : ℕ) := by exact_mod_cast hd.strict h
    linarith
  exact intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn ⟨h0,ht⟩

lemma calibrated_of_fractions (hd : Interior d) {U : ℝ} {r : V → ℝ}
    (hu : 0 < U) (hr : ∀ i, 0 < r i) (hs : ∑ i, r i = 1)
    (he : ∀ i, U * (r i * (1-r i)) = d i) :
    Calibrated (fun i => Real.sqrt (U*r i)) d := by
  let p (i : V) := Real.sqrt (U*r i)
  have hp (i : V) : 0 < p i := Real.sqrt_pos_of_pos (mul_pos hu (hr i))
  have hp2 (i : V) : p i ^ 2 = U*r i := Real.sq_sqrt (mul_pos hu (hr i)).le
  have ht : total p = U := by simp only [total,hp2,← mul_sum,hs,mul_one]
  refine ⟨hp,hd.positive,?_,hd.even⟩
  intro i
  rw [centre_degree p i hp,← he,ht,show p i ^4 = (p i ^2)^2 by ring,hp2]
  field_simp

theorem calibrate [Nonempty V] (hd : Interior d) :
    ∃ p, Calibrated p d := by
  obtain ⟨h,_,hh⟩ := exists_max_image univ d univ_nonempty
  obtain ⟨t,ht,hs⟩ := centre_fraction hd h
  let r (i : V) := if i = h then t else (1-t) * smaller ((d i : ℝ) / d h) t
  have hh' : (0 : ℝ) < d h := by exact_mod_cast hd.positive h
  have h0 := ht.1
  have h1 := sub_pos.mpr ht.2
  have hp : 0 < (d h:ℝ) / (t*(1-t)) := div_pos hh' (mul_pos h0 h1)
  refine ⟨_,calibrated_of_fractions (r := r) hd hp ?_ ?_ ?_⟩
  · intro i
    have hi : (0 : ℝ) < d i := by exact_mod_cast hd.positive i
    unfold r smaller
    split <;> positivity
  · rw [← add_sum_erase _ r (mem_univ h)]
    have he : (∑ i ∈ univ.erase h, r i) = (1-t) * 1 := by
      conv_rhs => rhs; rw [← hs]
      rw [mul_sum]
      exact sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
    rw [he]
    simp [r]
  intro i
  by_cases e : i = h
  · simp only [e,r,↓reduceIte]
    field_simp
  have ha : (d i : ℝ) / d h ≤ 1 := (div_le_one hh').mpr (by exact_mod_cast hh i (mem_univ _))
  simp only [r,ite_eq_right e,smaller_root ha ht]
  field_simp

end TreeCounts
