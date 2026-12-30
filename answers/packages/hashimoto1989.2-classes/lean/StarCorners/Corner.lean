module

public import StarCorners.Form

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace StarCorners

private def col {A : Type} [Ring A] [Algebra ℂ A] (p q : A) (f g : Polynomial ℂ) :=
  corner p q f + q * corner p q g

private lemma leftCol {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (f g : Polynomial ℂ) :
    p * col p q f g = corner p q (f + X * g) := by
  simp only [col, corner, map_add, map_mul, aeval_X, mul_add, ← mul_assoc, hp]

private lemma stay {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q) (x : A)
    (hx : x ∈ Algebra.adjoin ℂ ({p,q} : Set A)) :
    ∀ f g : Polynomial ℂ, ∃ u v, x * col p q f g = col p q u v := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    intro f g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h <;> subst z
    · refine ⟨f + X*g, 0, ?_⟩
      rw [leftCol p q hp]
      simp [col, corner]
    · refine ⟨0, f+g, ?_⟩
      simp [col, corner, mul_add, ← mul_assoc, hq]
  | algebraMap r =>
    intro f g
    refine ⟨C r*f, C r*g, ?_⟩
    simp only [col, corner, map_mul, aeval_C, mul_add, ← Algebra.smul_def, mul_smul_comm]
  | add a b _ _ ha hb =>
    intro f g
    obtain ⟨u,v,hu⟩ := ha f g
    obtain ⟨r,s,hr⟩ := hb f g
    refine ⟨u+r,v+s,?_⟩
    rw [add_mul, hu, hr]
    simp only [col, corner, map_add, mul_add]
    abel
  | mul a b _ _ ha hb =>
    intro f g
    obtain ⟨r,s,hr⟩ := hb f g
    rw [mul_assoc, hr]
    exact ha r s

/-- Compression by the first idempotent gives a polynomial in the alternating product. See `lem:corner`. -/
theorem sandwich {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q)
    (x : A) (hx : x ∈ Algebra.adjoin ℂ ({p,q} : Set A)) :
    ∃ f : Polynomial ℂ, p * x * p = corner p q f := by
  obtain ⟨f,g,h⟩ := stay p q hp hq x hx 1 0
  have hz : col p q 1 0 = p := by simp [col,corner]
  rw [hz] at h
  exact ⟨f + X * g, by rw [mul_assoc,h,leftCol p q hp]⟩

/-- The compressed polynomial on the normal pair is scalar on the first coordinate. See `lem:eval`. -/
theorem scalarEval (c : ℂ) (f : Polynomial ℂ) : corner E (F c) f = f.eval c • E := by
  obtain ⟨he, _, hfe, _⟩ := standard c
  have aux (n : ℕ) : E * (E * F c * E)^n = c^n • E := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, hfe, smul_mul_assoc, mul_smul_comm, he, smul_smul, pow_succ]
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    unfold corner at *
    rw [map_add, mul_add, hf, hg, eval_add, add_smul]
  | monomial n a =>
    unfold corner
    rw [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, aux, smul_smul, eval_monomial]

end StarCorners
