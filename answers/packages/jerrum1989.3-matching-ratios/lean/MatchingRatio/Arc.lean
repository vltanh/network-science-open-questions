module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Linarith

@[expose] public section

open Matrix Finset

namespace MatchingRatio.Linear

variable {I : Type*} [DecidableEq I]

/-- An endpoint at none represents the fixed zero coordinate. -/
def site (i : Option I) : I → ℤ :=
  match i with
  | none => 0
  | some x => Pi.single x 1

def Arc (a : I → ℤ) : Prop := ∃ i j : Option I, a = site i - site j

theorem unit_arc (i : I) : Arc (Pi.single i 1) :=
  ⟨some i,none,by simp [site]⟩

theorem restrict_site {J : Type*} [DecidableEq J] {f : J → I} (hf : Function.Injective f)
    (i : Option I) : ∃ j : Option J, site i ∘ f = site j := by
  cases i with
  | none => exact ⟨none,rfl⟩
  | some x =>
    by_cases a : ∃ y, f y = x
    · obtain ⟨y,rfl⟩ := a
      exact ⟨some y,by ext; simp [site,Pi.single_apply,hf.eq_iff]⟩
    push Not at a
    exact ⟨none,by ext; simp [site,a]⟩

theorem Arc.restrict {a : I → ℤ} (ha : Arc a) {J : Type*} [DecidableEq J] {f : J → I}
    (hf : Function.Injective f) : Arc (a ∘ f) := by
  obtain ⟨i,j,rfl⟩ := ha
  obtain ⟨u,e⟩ := restrict_site hf i
  obtain ⟨v,d⟩ := restrict_site hf j
  exact ⟨u,v,by rw [← e,← d]; rfl⟩

variable [Fintype I]

theorem Arc.leaf {a : I → ℤ} (ha : Arc a) (hs : ∑ i, a i ≠ 0) :
    ∃ i, |a i| = 1 ∧ ∀ j, j ≠ i → a j = 0 := by
  obtain ⟨u,v,rfl⟩ := ha
  rcases u with _|u <;> rcases v with _|v
  · simp [site] at hs
  · exact ⟨v,by simp [site],fun j ne => by simp [site,ne]⟩
  · exact ⟨u,by simp [site],fun j ne => by simp [site,ne]⟩
  simp [site,sum_sub_distrib,Pi.single_apply] at hs

theorem arc_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i, Arc (M i)) :
    |M.det| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases p : ∀ i, ∑ j, M i j = 0
    · have a : M *ᵥ (1 : Fin (n+1) → ℤ) = 0 := by
        ext i
        simpa [mulVec,dotProduct] using p i
      have b := det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors a (i := 0) (by simp)
      simp [b]
    push Not at p
    obtain ⟨i,z⟩ := p
    obtain ⟨j,k,d⟩ := (h i).leaf z
    rw [det_succ_row M i,sum_eq_single j]
    · rw [abs_mul,abs_mul,k,abs_pow,abs_neg,abs_one,one_pow,one_mul,one_mul]
      exact ih _ (fun l => (h _).restrict (Fin.succAbove_right_injective))
    · intro b _ ne
      simp [d b ne]
    simp

theorem arc_det (M : Matrix I I ℤ) (h : ∀ i, Arc (M i)) : |M.det| ≤ 1 := by
  let e := (Fintype.equivFin I).symm
  rw [← det_submatrix_equiv_self e M]
  exact arc_fin _ fun i => (h _).restrict e.injective

end MatchingRatio.Linear
