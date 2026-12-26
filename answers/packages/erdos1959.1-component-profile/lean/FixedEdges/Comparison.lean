module

public import FixedEdges.Cycles
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Total variation control for profile approximations. -/

public noncomputable section
open SimpleGraph Finset
open scoped Classical

namespace FixedEdges

variable {n m : ℕ} {w : SimpleGraph (Fin n) → ℝ}
  {P : SimpleGraph (Fin n) → Prop}

private lemma total (w : SimpleGraph (Fin n) → ℝ) :
    mass n m w (fun _ => True) = ∑ G ∈ graphs n m, w G := by
  apply sum_congr _ (fun _ _ => rfl)
  ext G
  simp

lemma mass_bounds (hw : ∀ G ∈ graphs n m, 0 ≤ w G) :
    0 ≤ mass n m w P ∧ mass n m w P ≤ mass n m w (fun _ => True) := by
  rw [total, mass]
  exact ⟨sum_nonneg (fun G hg => hw G (mem_filter.mp hg).1),
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun G hg _ => hw G hg)⟩

private lemma identity (hw : ∀ G ∈ graphs n m, 0 ≤ w G) (P : SimpleGraph (Fin n) → Prop) :
    tilted n m w P * (graphs n m).card - ((graphs n m).filter P).card =
      ∑ G ∈ graphs n m, (tilted n m w P - (if P G then 1 else 0)) * (1 - w G) := by
  let v := tilted n m w P
  have he : v * mass n m w (fun _ => True) = mass n m w P := by
    by_cases h : mass n m w (fun _ => True) = 0
    · obtain ⟨h₁, h₂⟩ := mass_bounds (P := P) hw
      rw [h, mul_zero]
      exact le_antisymm h₁ (h₂.trans_eq h)
    · exact div_mul_cancel₀ _ h
  calc
    _ = (v * (graphs n m).card - v * mass n m w (fun _ => True)) -
        ((((graphs n m).filter P).card : ℝ) - mass n m w P) := by
      rw [he]
      dsimp [v]
      ring
    _ = _ := by
      rw [total]
      simp only [mass, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
        ite_mul, one_mul, zero_mul, ← sum_filter, v, mul_one]
      ring

/-- The same mean absolute error bound holds for every event after normalization. -/
theorem comparison (hw : ∀ G ∈ graphs n m, 0 ≤ w G) (P : SimpleGraph (Fin n) → Prop) :
    |tilted n m w P - prob n m P| ≤
      (∑ G ∈ graphs n m, |1 - w G|) / (graphs n m).card := by
  by_cases h : (graphs n m).card = 0
  · have h₀ := card_eq_zero.mp h
    simp [prob, tilted, mass, h₀]
  have hc : 0 < ((graphs n m).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  obtain ⟨h₁, h₂⟩ := mass_bounds (P := P) hw
  have ht : 0 ≤ tilted n m w P := div_nonneg h₁ (h₁.trans h₂)
  have hu : tilted n m w P ≤ 1 := div_le_one_of_le₀ h₂ (h₁.trans h₂)
  rw [le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul]
  rw [sub_mul, prob, div_mul_cancel₀ _ hc.ne', identity hw P]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro G _
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_le]
  split <;> constructor <;> linarith

/-- Uniform relative accuracy on retained profiles suffices. The rest may be
assigned weight zero. -/
theorem omitted (good : SimpleGraph (Fin n) → Prop) (δ : ℝ) (hd : 0 ≤ δ)
    (hw : ∀ G ∈ graphs n m, 0 ≤ w G)
    (hr : ∀ G ∈ graphs n m, good G → |1 - w G| ≤ δ)
    (ho : ∀ G ∈ graphs n m, ¬good G → w G = 0)
    (P : SimpleGraph (Fin n) → Prop) :
    |tilted n m w P - prob n m P| ≤ δ + prob n m (fun G => ¬ good G) := by
  apply (comparison hw P).trans
  have h : (∑ G ∈ graphs n m, |1 - w G|) ≤
      ∑ G ∈ graphs n m, (δ + if ¬good G then (1 : ℝ) else 0) := by
    apply sum_le_sum
    intro G hg
    split
    · next hng => simpa [ho G hg hng] using hd
    · next hng => simpa using hr G hg (not_not.mp hng)
  have he : (∑ G ∈ graphs n m, if ¬good G then (1 : ℝ) else 0) =
      (@filter _ (fun G => ¬good G) (Classical.decPred _) (graphs n m)).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr! 5
  rw [sum_add_distrib, he, sum_const, nsmul_eq_mul] at h
  apply (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans
  rw [add_div]
  apply add_le_add _ le_rfl
  by_cases h₀ : (graphs n m).card = 0
  · simpa [h₀] using hd
  · rw [mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr h₀)]

open Filter Topology

/-- The event may vary with n. Uniformity over events follows by applying
the bound to a maximizing choice for each n. -/
theorem uniform_law (m : ℕ → ℕ)
    (w : ∀ n, SimpleGraph (Fin n) → ℝ)
    (good : ∀ n, SimpleGraph (Fin n) → Prop) (δ : ℕ → ℝ) (hd : ∀ n, 0 ≤ δ n)
    (hw : ∀ n G, G ∈ graphs n (m n) → 0 ≤ w n G)
    (hr : ∀ n G, G ∈ graphs n (m n) → good n G → |1 - w n G| ≤ δ n)
    (ho : ∀ n G, G ∈ graphs n (m n) → ¬good n G → w n G = 0)
    (he : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto (fun n => prob n (m n) (fun G => ¬ good n G)) atTop (𝓝 0))
    (P : ∀ n, SimpleGraph (Fin n) → Prop) :
    Tendsto (fun n => |tilted n (m n) (w n) (P n) - prob n (m n) (P n)|) atTop (𝓝 0) := by
  have h := he.add ht
  rw [add_zero] at h
  exact squeeze_zero' (.of_forall (fun _ => abs_nonneg _))
    (.of_forall (fun n => omitted (good n) _ (hd n) (hw n) (hr n) (ho n) (P n))) h

end FixedEdges
