module

public import StarCorners.Occurrence

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace StarCorners

/-- A quotient spanned by its unit has a character precisely when the unit survives. See `lem:character`. -/
theorem scalarQuotient {A : Type} [Ring A] [Algebra ℂ A]
    (h : Function.Surjective (algebraMap ℂ A)) :
    Nonempty (A →ₐ[ℂ] ℂ) ↔ (1 : A) ≠ 0 := by
  constructor
  · rintro ⟨φ⟩ h0
    have h' := congrArg φ h0
    rw [map_one, map_zero] at h'
    exact one_ne_zero h'
  intro h0
  let _ : Nontrivial A := ⟨1,0,h0⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ A) ⟨(algebraMap ℂ A).injective,h⟩
  exact ⟨e.symm.toAlgHom⟩

/-- A single monic polynomial or the zero polynomial gives all allowed nondegenerate parameters. See `thm:polynomial`. -/
theorem polynomialTest {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q)
    (hgen : Algebra.adjoin ℂ ({p,q} : Set A) = ⊤) :
    ∃ g : Polynomial ℂ, (g = 0 ∨ g.Monic) ∧ corner p q g = 0 ∧
      ∀ c : ℂ, c ≠ 0 → c ≠ 1 → (realizes p q c ↔ g.eval c = 0) := by
  let R (n : ℕ) := ∃ f : Polynomial ℂ, corner p q f = 0 ∧ f ≠ 0 ∧ f.natDegree = n
  by_cases h : ∃ n, R n
  · obtain ⟨f, hf, hn, hd⟩ := Nat.find_spec h
    let g := f * C f.leadingCoeff⁻¹
    have hm : g.Monic := monic_mul_leadingCoeff_inv hn
    have hz : corner p q g = 0 := by
      unfold corner at hf ⊢
      unfold g
      rw [map_mul, ← mul_assoc, hf, zero_mul]
    refine ⟨g,Or.inr hm,hz,?_⟩
    have hmin : ∀ t : Polynomial ℂ, corner p q t = 0 → t ≠ 0 → g.natDegree ≤ t.natDegree := by
      intro t ht hne
      have hc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hn)
      change (f * C f.leadingCoeff⁻¹).natDegree ≤ _
      rw [natDegree_mul_C hc,hd]
      exact Nat.find_min' h ⟨t,ht,hne,rfl⟩
    intro c h0 h1
    exact (classify p q hp hq c h0 h1 hgen).trans (rootTest p q g hm hz hmin c)
  · refine ⟨0, Or.inl rfl, by simp [corner], ?_⟩
    intro c h0 h1
    rw [classify p q hp hq c h0 h1 hgen, eval_zero]
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    intro f hf
    have hz : f = 0 := by
      by_contra hn
      exact h ⟨_,f,hf,hn,rfl⟩
    simp [hz]

end StarCorners
