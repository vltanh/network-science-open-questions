module

public import ExcessSolver.Response

@[expose] public section
open Finset Function PowerSeries
open scoped Classical
noncomputable section

namespace ExcessSolver


private def improve (A : P) (f : S) : S :=
  PowerSeries.mk fun n => if n = 0 then 1 else coeff n f - coeff n (sub f A)/pivot A n

private lemma start (A : P) (f : S) : coeff 0 (improve A f) = 1 := by
  simp [improve]

private lemma advance (A : P) (ha : regular A) (n : ℕ) (f g : S)
    (hf : coeff 0 f = 1) (hg : coeff 0 g = 1)
    (he : ∀ i < n, coeff i f = coeff i g) :
    ∀ i < n+1, coeff i (improve A f) = coeff i (improve A g) := by
  intro i hi
  by_cases h : i = 0
  · simp [h, start]
  have hp := ha.2.2.2 i (by omega)
  have hr := response A f g i (by omega) hf hg fun j hj => he j (by omega)
  simp only [improve, coeff_mk, ite_eq_right h]
  field_simp
  linear_combination -hr

private lemma fixed (A : P) (ha : regular A) :
    ∃ f, coeff 0 f = 1 ∧ improve A f = f := by
  let F (n : ℕ) := (improve A)^[n] (1:S)
  have hF (n : ℕ) : coeff 0 (F n) = 1 := by
    cases n with
    | zero => simp [F]
    | succ n => simp [F, iterate_succ_apply', start]
  have hg (n k : ℕ) (hk : n ≤ k) : ∀ i < n, coeff i (F n) = coeff i (F k) := by
    induction n generalizing k with
    | zero => exact fun _ hi => False.elim (by omega)
    | succ n ih =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      simp only [F, iterate_succ_apply']
      exact advance A ha n _ _ (hF n) (hF k) (ih k (by omega))
  let f := PowerSeries.mk (fun i => coeff i (F (i+1)))
  have hf : coeff 0 f = 1 := (coeff_mk _ _).trans (hF _)
  refine ⟨f, hf, PowerSeries.ext fun n => ?_⟩
  have hh : ∀ i < n, coeff i f = coeff i (F n) := by
    intro i hi
    exact (coeff_mk _ _).trans (hg (i+1) n hi i (by omega))
  have hu := advance A ha n _ _ hf (hF n) hh n (by omega)
  simpa only [f, coeff_mk, F, iterate_succ_apply'] using hu

/-- A regular equation determines a unique unit series. See `thm:construction`. -/
theorem construction (A : P) (ha : regular A) :
    ∃! f : S, coeff 0 f = 1 ∧ sub f A = 0 := by
  obtain ⟨f,hf,ht⟩ := fixed A ha
  have he : sub f A = 0 := by
    ext n
    rw [map_zero]
    by_cases h : n = 0
    · exact h ▸ (sub_origin f hf A).trans ha.1
    have h₁ := congrArg (coeff n) ht
    simp only [improve, coeff_mk, ite_eq_right h] at h₁
    have h₂ := ha.2.2.2 n (by omega)
    field_simp at h₁
    linear_combination -h₁
  refine ⟨f, ⟨hf,he⟩, ?_⟩
  rintro g ⟨hg,hg'⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn,hf,hg]
    have h := response A g f n (by omega) hg hf ih
    rw [he, hg', sub_self, eq_comm] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ha.2.2.2 _ (by omega)))

private lemma first (p : P) : coeff 1 (sub 1 p) = origin (part 0 p) := by
  have h0 : coeff 0 (1:S) = 1 := by simp
  induction p using MvPolynomial.induction_on with
  | C a => simp [sub, part]
  | add p q hp hq => simp [part, hp, hq] at *
  | mul_X p i h =>
    rw [map_mul (sub 1), coeff_one_mul, h]
    have hp := sub_origin 1 h0 p
    rw [coeff_zero_eq_constantCoeff_apply] at hp
    fin_cases i <;> norm_num [part, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, sub, origin, MvPolynomial.eval₂Hom_X', D] at hp h ⊢
    rw [hp]

/-- The initial derivative is the ratio of the initial partial and first pivot. See `lem:slope`. -/
theorem slope (A : P) (f : S) (hf : coeff 0 f = 1) (he : sub f A = 0) :
    pivot A 1 * coeff 1 f = -origin (part 0 A) := by
  have h0 : coeff 0 (1:S) = 1 := by simp
  have hs := response A f 1 1 (by omega) hf h0 (by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hf.trans h0.symm)
  simpa [first, he, eq_comm] using hs

/-- The ordinary and primed equations are regular and have opposite slopes. See `prop:instances`. -/
theorem instances : regular ordinary ∧ regular primed ∧
    -origin (part 0 ordinary) / pivot ordinary 1 = 1 ∧
    -origin (part 0 primed) / pivot primed 1 = -1 := by
  have hc (i : Fin 3) (n : ℕ) : MvPolynomial.pderiv i (n:P) = 0 := by
    simp
  have h₃ (i : Fin 3) : MvPolynomial.pderiv i (3:P) = 0 := by simpa using hc i 3
  have h₂₇ (i : Fin 3) : MvPolynomial.pderiv i (27:P) = 0 := by simpa using hc i 27
  norm_num [h₃, h₂₇, regular, ordinary, primed, pivot, part, z, v, w, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, origin]
  constructor <;> intro n hn <;> positivity

end ExcessSolver
