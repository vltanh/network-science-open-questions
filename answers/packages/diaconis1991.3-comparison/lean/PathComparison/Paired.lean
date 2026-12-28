module

public import PathComparison.Range

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathComparison

/-- A column with longer traffic and incompatible orientations is strictly below one in `lem:strict`. -/
theorem strictColumn {I : Type} [Fintype I] [Nonempty I] (c : I → ℝ)
    (a b : I) (D u v p : ℝ) (hp : 0 < p) (hu : 2*p ≤ u) (hD : D = max u v)
    (ha : c a + p ≤ u) (hb : c b < v ∨ v < u ∧ c b ≤ v)
    (ho : ∀ i, i ≠ a → i ≠ b → 2*c i ≤ u+v ∧ (2*c i = u+v → min u v = 0)) :
    peak (fun i => c i / D) < 1 := by
  have ud : u ≤ D := hD.symm ▸ le_max_left _ _
  have vd : v ≤ D := hD.symm ▸ le_max_right _ _
  have dp : 0 < D := by linarith
  obtain ⟨i, he⟩ := peak_eq (fun i => c i / D)
  rw [he, div_lt_one dp]
  by_cases hi : i = a
  · rw [hi]
    linarith
  by_cases hj : i = b
  · rw [hj]
    rcases hb with hb|hb <;> linarith
  obtain ⟨h, h0⟩ := ho i hi hj
  by_contra! hge
  have hmin := h0 (by linarith)
  have : 0 < min u v := lt_min (by linarith) (by linarith)
  linarith

/-- A paired column takes its maximum on the diagonal in `lem:paired`. -/
theorem pairedMin {F : Type} [Fintype F] [Nonempty F] (C : F → F → ℝ)
    (D : F → ℝ) (hD : ∀ f, 0 < D f) (hc : ∀ i f, C i f ≤ C f f) :
    ∀ f, column (scaled C D) f = C f f / D f := by
  intro f
  refine le_antisymm (peak_le _ _ fun i => ?_) (le_peak (fun i => scaled C D i f) f)
  exact div_le_div_of_nonneg_right (hc i f) (hD f).le

/-- Universal dominance for paired traffic is equivalent to constant loads on interacting edges in `thm:regular`. -/
theorem regular {F : Type} [Fintype F] [Nonempty F] (C : F → F → ℝ) (D : F → ℝ)
    (hp : ∀ f, 0 < D f) (hd : ∀ i, ∑ f, C i f = D i)
    (hc : ∀ i f, C i f = C f i) (hn : ∀ i f, 0 ≤ C i f) :
    (∀ z, profile z → ratio (scaled C D) z ≤ 1) ↔
      ∀ i f, 0 < C i f → D i = D f := by
  have an : ∀ i f, 0 ≤ scaled C D i f :=
    fun i f => div_nonneg (hn i f) (hp f).le
  constructor
  · intro h
    let u := fun i f => D i * scaled C D i f - C i f
    let v := fun i f => u i f + u f i
    have rowle : ∀ i, ∑ f, u i f ≤ 0 := by
      intro i
      obtain ⟨z, hz, he⟩ := (upperBound (scaled C D) an).1
      have bound : ∑ f, scaled C D i f ≤ 1 :=
        (le_peak (fun j => ∑ f, scaled C D j f) i).trans (he.symm.le.trans (h z hz))
      simp only [u, sum_sub_distrib, ← mul_sum, hd]
      exact sub_nonpos.mpr (mul_le_of_le_one_right (hp i).le bound)
    have total : ∑ i, ∑ f, v i f ≤ 0 := by
      have z : ∑ i, ∑ f, u i f ≤ 0 := sum_nonpos fun i _ => rowle i
      simp only [v, sum_add_distrib]
      rw [sum_comm (f := fun i f => u f i)]
      exact add_nonpos z z
    have ident : ∀ i f, v i f = C i f * (D i - D f)^2 / (D i * D f) := by
      intro i f
      dsimp [v, u, scaled]
      rw [hc f i]
      have hi := hp i
      have hf := hp f
      field_simp
      ring
    have vn : ∀ i f, 0 ≤ v i f := by
      intro i f
      rw [ident]
      exact div_nonneg (mul_nonneg (hn i f) (sq_nonneg _)) (mul_pos (hp i) (hp f)).le
    intro i f hif
    have le₁ : v i f ≤ ∑ g, v i g :=
      single_le_sum (fun g _ => vn i g) (mem_univ f)
    have le₂ : ∑ g, v i g ≤ ∑ j, ∑ g, v j g :=
      single_le_sum (fun j _ => sum_nonneg fun g _ => vn j g) (mem_univ i)
    by_contra hne
    have p : 0 < v i f := by
      rw [ident]
      exact div_pos (mul_pos hif (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (mul_pos (hp i) (hp f))
    exact (not_lt.mpr total) ((p.trans_le le₁).trans_le le₂)
  · intro h z hz
    refine ((upperBound (scaled C D) an).2 ⟨z, hz, rfl⟩).trans ?_
    apply peak_le
    intro i
    have same : ∀ f, scaled C D i f = C i f * (D i)⁻¹ := by
      intro f
      rcases lt_or_eq_of_le (hn i f) with hf|hf
      · simp only [scaled, div_eq_mul_inv, h i f hf]
      · simp [scaled, ← hf]
    simp only [same, ← sum_mul, hd, mul_inv_cancel₀ (hp i).ne', le_refl]

end PathComparison
