module

public import BondClusters.Sampling

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BondClusters

variable {V : Type}

/-- The boundary exponent updates by a nonnegative increment. See `lem:cost`. -/
theorem costs (k n e m : ℕ) (he : e ≤ k*n) (hm : m ≤ k) :
    2*k*(n+1) - 2*(e+m) = (2*k*n - 2*e) + (2*k - 2*m) := by
  rw [mul_add,mul_one,mul_add,mul_assoc 2 k n]
  omega

/-- Above the critical circumference some gap exceeds the range. See `lem:gap`. -/
theorem lineCut {D : Type} [Fintype D] (g : D → ℕ) (k : ℕ)
    (h : Fintype.card D * k < ∑ i, g i) : ∃ i, k < g i := by
  by_contra! hn
  have hh := sum_le_sum (s:=univ) (fun i _ => hn i)
  exact h.not_ge (by simpa using hh)

/-- At the critical circumference all short gaps must equal the range. See `lem:equal`. -/
theorem exactCut {D : Type} [Fintype D] (g : D → ℕ) (k : ℕ)
    (he : (∑ i, g i) = Fintype.card D * k) (h : ∀ i, g i ≤ k) : ∀ i, g i = k := by
  intro i
  by_contra hne
  have hh := sum_lt_sum (s:=univ) (f:=g) (g:=fun _ => k) (fun j _ => h j)
    ⟨i,mem_univ _,lt_of_le_of_ne (h i) hne⟩
  rw [he] at hh
  simp at hh

/-- The cycle contribution differs from the marked path by an explicit factor. See `thm:wrap`. -/
theorem wrap (p : ℝ) (n b : ℕ) :
    (1-p)^b * (p^(n+1) + (n+1:ℝ) * p^n * (1-p)) -
      (n+1:ℝ) * p^n * (1-p)^(b+2) =
      (1 + (n+1:ℝ)*(1-p)) * p^(n+1) * (1-p)^b := by
  ring

end BondClusters
