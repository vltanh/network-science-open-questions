module

public import StarCorners.Corner

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace StarCorners

variable {A : Type} [Ring A] [Algebra ℂ A]

private lemma cornerZero (p q : A) (hp : p * p = p) (hq : q * q = q)
    (c : ℂ) (ha : allowed p q c) (Y : Mat) (hy : (0,Y) ∈ paired p q c) :
    Y 0 0 = 0 := by
  obtain ⟨he, hf, _⟩ := standard c
  obtain ⟨f, h⟩ := sandwich (p,E) (q,F c) (Prod.ext hp he) (Prod.ext hq hf) (0,Y) hy
  unfold corner at h
  rw [aeval_prod_apply] at h
  have hz : corner p q f = 0 := by
    simpa [corner] using (congrArg Prod.fst h).symm
  have h₂ : E * Y * E = corner E (F c) f := congrArg Prod.snd h
  rw [scalarEval, ha f hz, zero_smul] at h₂
  have hh := congrFun (congrFun h₂ 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hh
  simpa [E] using hh

private lemma pairQ (p q : A) (c : ℂ) : (q,F c) ∈ paired p q c :=
  Algebra.subset_adjoin (by simp)

/-- The upper left corner and its translates detect every matrix entry. See `lem:detect`. -/
theorem detect {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q) (c : ℂ) (hc : c ≠ 0) (ho : c ≠ 1)
    (ha : allowed p q c) (Y : Mat) (hy : (0,Y) ∈ paired p q c) : Y = 0 := by
  have cut := cornerZero p q hp hq c ha
  have hq' := pairQ p q c
  have hL : (0,F c * Y) ∈ paired p q c := by
    simpa using (paired p q c).mul_mem hq' hy
  have hR : (0,Y * F c) ∈ paired p q c := by
    simpa using (paired p q c).mul_mem hy hq'
  have hB : (0,F c * Y * F c) ∈ paired p q c := by
    simpa using (paired p q c).mul_mem hL hq'
  have h00 := cut Y hy
  have h10 : Y 1 0 = 0 := by
    simpa [F, Matrix.mul_apply, Fin.sum_univ_two, h00] using cut _ hL
  have hD : c * (1 - c) ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr ho.symm)
  have h01 : Y 0 1 = 0 := by
    apply (mul_eq_zero.mp (show Y 0 1 * (c*(1-c)) = 0 from ?_)).resolve_right hD
    simpa [F, Matrix.mul_apply, Fin.sum_univ_two, h00] using cut _ hR
  have h11 : Y 1 1 = 0 := by
    apply (mul_eq_zero.mp (show Y 1 1 * (c*(1-c)) = 0 from ?_)).resolve_right hD
    have hh := cut _ hB
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hh
    simpa [F,h00,h10,h01] using hh
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00,h01,h10,h11]

/-- A prescribed normal pair gives an algebra homomorphism exactly at an allowed parameter. See `thm:test`. -/
theorem classify {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q) (c : ℂ) (hc : c ≠ 0) (ho : c ≠ 1)
    (hgen : Algebra.adjoin ℂ ({p,q} : Set A) = ⊤) :
    realizes p q c ↔ allowed p q c := by
  constructor
  · rintro ⟨φ, h₁, h₂⟩ f hf
    have h : corner E (F c) f = 0 := by
      simpa only [corner, map_mul, ← aeval_algHom_apply, h₁, h₂, map_zero] using congrArg φ hf
    rw [scalarEval] at h
    simpa [E] using congrFun (congrFun h 0) 0
  intro ha
  let S := paired p q c
  let π : S →ₐ[ℂ] A := (AlgHom.fst ℂ A Mat).comp S.val
  let ψ : S →ₐ[ℂ] Mat := (AlgHom.snd ℂ A Mat).comp S.val
  let l : S := ⟨(p,E),Algebra.subset_adjoin (by simp)⟩
  let r : S := ⟨(q,F c),pairQ p q c⟩
  have hi : Function.Injective π := by
    apply (injective_iff_map_eq_zero π).mpr
    rintro ⟨⟨x,Y⟩,hy⟩ hx
    change x = 0 at hx
    subst x
    apply Subtype.ext
    exact Prod.ext rfl (detect p q hp hq c hc ho ha Y hy)
  have hs : Function.Surjective π := by
    have sub : Algebra.adjoin ℂ ({p,q} : Set A) ≤ π.range := by
      apply Algebra.adjoin_le
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with h | h <;> subst z
      · exact ⟨l,rfl⟩
      · exact ⟨r,rfl⟩
    rw [hgen] at sub
    intro z
    exact sub (show z ∈ (⊤ : Subalgebra ℂ A) from trivial)
  let e := AlgEquiv.ofBijective π ⟨hi,hs⟩
  have hp' : e.symm p = l := e.symm_apply_eq.mpr rfl
  have hq' : e.symm q = r := e.symm_apply_eq.mpr rfl
  refine ⟨ψ.comp e.symm.toAlgHom, ?_, ?_⟩
  · change ψ (e.symm p) = E
    rw [hp']
    rfl
  · change ψ (e.symm q) = F c
    rw [hq']
    rfl

/-- A monic relation of least degree gives the complete scalar test. See `thm:root`. -/
theorem rootTest {A : Type} [Ring A] [Algebra ℂ A] (p q : A) (g : Polynomial ℂ)
    (hg : g.Monic) (hz : corner p q g = 0)
    (hmin : ∀ f : Polynomial ℂ, corner p q f = 0 → f ≠ 0 → g.natDegree ≤ f.natDegree)
    (c : ℂ) : allowed p q c ↔ g.eval c = 0 := by
  constructor
  · exact fun h => h g hz
  intro he f hf
  have hr : corner p q (f %ₘ g) = 0 := by
    have ht := congrArg (corner p q) (modByMonic_add_div f g)
    rw [hf] at ht
    unfold corner at *
    rwa [map_add, map_mul, mul_add, ← mul_assoc, hz, zero_mul, add_zero] at ht
  have hzero : f %ₘ g = 0 := by
    by_contra hn
    exact (not_lt.mpr (hmin _ hr hn)) (natDegree_lt_natDegree hn (degree_modByMonic_lt f hg))
  conv_lhs => rw [← modByMonic_add_div f g]
  simp [hzero, he]

end StarCorners
