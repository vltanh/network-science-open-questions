module

public import StopRoutes.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StopRoutes

section

variable {X : Type} [Fintype X]

lemma dual (P : X → X → ℝ) (v f : X → ℝ) :
    (∑ i, (v i - advance P v i) * f i) =
    ∑ i, v i * (f i - ∑ j, P i j * f j) := by
  simp only [advance, sub_mul, mul_sub, sum_sub_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => v j * (P j i * f i))]

lemma inversion {p : X → ℝ} {P Z : X → X → ℝ} (h : Kernel p P Z)
    (v : X → ℝ) (z : X) :
    (∑ i, (v i - advance P v i) * Z i z) = v z - (∑ i, v i) * p z := by
  rw [dual P v (fun i => Z i z)]
  simp only [h.inv, mul_sub, sum_sub_distrib, sum_mul]
  simp [Point]

lemma identityRow {p : X → ℝ} {P Z : X → X → ℝ} (h : Kernel p P Z)
    {σ μ v g : X → ℝ} (hv : Exit P σ μ v) (hc : ∑ i, g i = 0)
    (hg : ∀ i, g i - advance P g i = σ i - p i) (z : X) :
    v z = g z + (∑ i, (p i - μ i) * Z i z) + (∑ i, v i) * p z := by
  have a := inversion h v z
  have b := inversion h g z
  simp only [hv.2, sub_mul, sum_sub_distrib] at a
  simp only [hg, hc, sub_mul, sum_sub_distrib] at b
  simp only [sub_mul, sum_sub_distrib]
  linarith

lemma shift {p : X → ℝ} {P : X → X → ℝ}
    {σ g : X → ℝ} (hg : ∀ z, g z - advance P g z = σ z - p z)
    (w : X → ℝ) (hw : ∀ z, 0 ≤ g z + w z) :
    Exit P σ (fun z => p z - w z + advance P w z) (fun z => g z + w z) := by
  refine ⟨hw, fun z => ?_⟩
  have a := hg z
  simp only [advance, add_mul, sum_add_distrib] at a ⊢
  linarith

end

/-- Common terminal laws in the exit balance problem, `thm:common`. -/
theorem commonLaw {X I : Type} [Fintype X] (p : X → ℝ) (P Z : X → X → ℝ)
    (σ G : I → X → ℝ) (w : X → ℝ) (h : Kernel p P Z) (hg : Starts p P σ G)
    (hw : Envelope G w) : IsLeast {t | Feasible P σ t} (∑ z, w z) := by
  constructor
  · let μ := fun z => p z - w z + advance P w z
    have pos : ∀ z, 0 ≤ μ z := by
      intro z
      obtain ⟨i, hi⟩ := hw.2 z
      have e := (shift (hg.solve i) w (hw.1 i)).2 z
      have b : 0 ≤ advance P (fun y => G i y + w y) z :=
        sum_nonneg fun y _ => mul_nonneg (hw.1 i y) ((h.rows y).1 z)
      change _ = σ i z - μ z at e
      linarith [(hg.prob i).1 z]
    have mass : ∑ z, advance P w z = ∑ z, w z := by
      unfold advance
      rw [sum_comm]
      simp only [← mul_sum, show ∀ x, ∑ z, P x z = 1 from fun x => (h.rows x).2, mul_one]
    refine ⟨μ, ⟨pos, ?_⟩, fun i => ⟨_, shift (hg.solve i) w (hw.1 i), ?_⟩⟩
    · dsimp [μ]
      rw [sum_add_distrib, sum_sub_distrib, mass, h.prob.2]
      ring
    · simp only [sum_add_distrib, hg.center, zero_add, le_refl]
  · rintro t ⟨μ, _, he⟩
    let r := fun z => ∑ j, (p j - μ j) * Z j z
    have aux : ∀ z, w z ≤ r z + t * p z := by
      intro z
      obtain ⟨i, hi⟩ := hw.2 z
      obtain ⟨v, hv, ht⟩ := he i
      have e := identityRow h hv (hg.center i) (hg.solve i) z
      dsimp [r]
      linarith [hv.1 z, mul_le_mul_of_nonneg_right ht (h.prob.1 z)]
    have zero : ∑ z, r z = 0 := by
      by_cases hi : Nonempty I
      · obtain ⟨i⟩ := hi
        obtain ⟨v, hv, _⟩ := he i
        have eq : ∀ z, v z = G i z + r z + (∑ j, v j) * p z :=
          identityRow h hv (hg.center i) (hg.solve i)
        have a := sum_congr (s₁ := univ) rfl fun z _ => eq z
        rw [sum_add_distrib, sum_add_distrib, hg.center, ← mul_sum, h.prob.2] at a
        linarith
      · exact sum_eq_zero fun z _ => (hi ⟨(hw.2 z).choose⟩).elim
    have b := sum_le_sum (s := univ) fun i _ => aux i
    rw [sum_add_distrib, zero, ← mul_sum, h.prob.2, mul_one, zero_add] at b
    exact b

end StopRoutes
