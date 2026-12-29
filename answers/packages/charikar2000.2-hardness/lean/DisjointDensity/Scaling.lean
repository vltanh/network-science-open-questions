module

public import DisjointDensity.Sampling

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V C : Type}

private theorem sample_scale [Fintype V] [Fintype C] (H : Arc V) (h : ∀ u, ¬ H u u)
    (S T : Finset (V × C)) :
    (∑ f, scale (sample S f) (sample T f)) * Fintype.card C ≤
      Fintype.card (V → C) * scale S T := by
  let r : ℝ := Fintype.card C
  let n : ℝ := Fintype.card (V → C)
  have hx (X : Finset (V × C)) : (∑ f, (#(sample X f) : ℝ)) * r = n * #X := by
    unfold r n
    exact_mod_cast (sampleCounts V C H h X T).1
  let A (X : Finset (V × C)) := ∑ f, (#(sample X f) : ℝ)
  have hu : (∑ f, scale (sample S f) (sample T f)) ^ 2 ≤ A S * A T := by
    have hs := sum_mul_sq_le_sq_mul_sq univ
      (fun f => Real.sqrt (#(sample S f))) (fun f => Real.sqrt (#(sample T f)))
    simpa only [scale, A, Real.sqrt_mul (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      using hs
  apply le_of_sq_le_sq _ (by unfold scale; positivity)
  rw [mul_pow, mul_pow, scale, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ A S * A T * r ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg r)
    _ = (A S * r) * (A T * r) := by ring
    _ = n ^ 2 * ((#S : ℝ) * #T) := by unfold A; rw [hx S, hx T]; ring

private theorem full_sample [Fintype V] [Fintype C] (X : Finset V) (f : V → C) :
    sample (X ×ˢ univ) f = X := by ext; simp [sample]

private theorem full_scale [Fintype C] (S T : Finset V) :
    scale (S ×ˢ (univ : Finset C)) (T ×ˢ univ) = Fintype.card C * scale S T := by
  unfold scale
  rw [card_product, card_product, card_univ]
  push_cast
  rw [show (#S : ℝ)*Fintype.card C*(#T*Fintype.card C) =
      (Fintype.card C : ℝ)^2*(#S*#T) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Uniform duplication multiplies the disjoint optimum by the copy count. See `thm:scaling`. -/
theorem scaling (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H : Arc V) (h : ∀ u, ¬ H u u) (d : ℝ) (hd : 0 ≤ d) :
    Upper (blow C H) (Fintype.card C * d) ↔ Upper H d := by
  have hc : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  have hf : 0 < Fintype.card (V → C) := Fintype.card_pos
  constructor
  · intro hU S T hst
    let S' := S ×ˢ (univ : Finset C)
    let T' := T ×ˢ (univ : Finset C)
    have he : edges (blow C H) S' T' = edges H S T * Fintype.card C ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hf
      rw [← (sampleCounts V C H h S' T').2]
      simp [S', T', full_sample, mul_assoc]
    have hle := hU S' T' (disjoint_product.mpr (Or.inl hst))
    rw [he, full_scale] at hle
    push_cast at hle
    apply le_of_mul_le_mul_right _ (pow_pos hc 2)
    exact hle.trans_eq (by ring)
  · intro hU S T hst
    have hf' : 0 < (Fintype.card (V → C) : ℝ) := by exact_mod_cast hf
    have ht (f : V → C) : Disjoint (sample S f) (sample T f) :=
      disjoint_left.mpr fun _ h₁ h₂ =>
        disjoint_left.mp hst (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
    have hu := sum_le_sum (s := univ) fun f _ => hU _ _ (ht f)
    rw [← mul_sum] at hu
    have he : (∑ f, (edges H (sample S f) (sample T f) : ℝ)) * Fintype.card C ^ 2 =
        (Fintype.card (V → C) : ℝ) * edges (blow C H) S T := by
      exact_mod_cast (sampleCounts V C H h S T).2
    apply le_of_mul_le_mul_left _ hf'
    rw [← he]
    calc
      _ ≤ d * (∑ f, scale (sample S f) (sample T f)) * Fintype.card C ^ 2 :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ = (Fintype.card C * d) * ((∑ f, scale (sample S f) (sample T f)) *
        Fintype.card C) := by ring
      _ ≤ (Fintype.card C * d) * (Fintype.card (V → C) * scale S T) :=
        mul_le_mul_of_nonneg_left (sample_scale H h S T) (by positivity)
      _ = _ := by ring

end DisjointDensity
