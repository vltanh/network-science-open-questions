module

public import CycleExpansion.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CycleExpansion

/-- Sum a factorial moment of the detached cycle counts. See `thm:poisson`. -/
theorem poisson (w : ℂ) (b : ℕ) :
    HasSum (fun j : ℕ => (j.descFactorial b:ℂ)*w^j/(j.factorial:ℂ))
      (w^b * Complex.exp w) := by
  let f (j : ℕ) := (j.descFactorial b:ℂ)*w^j/(j.factorial:ℂ)
  have he : (∑ i ∈ range b, f i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hz := Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hi)
    simp [f, hz]
  have hx : HasSum (fun j => f (j+b)) (w^b * Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]
    refine ((NormedSpace.expSeries_div_hasSum_exp w).mul_left (w^b)).congr_fun ?_
    intro j
    have hm : j.factorial * (j+b).descFactorial b = (j+b).factorial := by
      simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left b j)
    have hj : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero j)
    have ht : ((j+b).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    have hc : (j.factorial:ℂ) * ((j+b).descFactorial b : ℂ) = ((j+b).factorial:ℂ) := by
      exact_mod_cast hm
    unfold f
    rw [pow_add]
    field_simp
    rw [← hc]
    ring
  have hh := (hasSum_nat_add_iff (f := f) b).mp hx
  rw [he, add_zero] at hh
  exact hh

/-- Separate all subcritical values of a decreasing rate from the threshold. See `lem:gap`. -/
theorem gap {I : Type} [Finite I] (f : (I → ℕ) → ℝ) (s : ℝ) (h : Antitone f) :
    ∃ t < s, ∀ l, f l < s → f l ≤ t := by
  by_contra! hno
  obtain ⟨x,hx,_⟩ := hno (s-1) (by linarith)
  let A := {l : I → ℕ // f l < s}
  have hs : ∀ x : A, ∃ y : A, f x.val < f y.val := by
    intro a
    obtain ⟨y,hy,hxy⟩ := hno (f a.val) a.property
    exact ⟨⟨y,hy⟩,hxy⟩
  choose next hn using hs
  let seq : ℕ → A := fun n => next^[n] ⟨x,hx⟩
  have hm : StrictMono (fun n => f (seq n).val) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change f (seq n).val < f (next^[n+1] (⟨x,hx⟩ : A)).val
    rw [Function.iterate_succ_apply']
    exact hn (seq n)
  obtain ⟨i,j,hij,hseq⟩ := wellQuasiOrdered_le (fun n => (seq n).val)
  exact (not_le_of_gt (hm hij)) (h hseq)

/-- Bound counts after concatenating fixed windows. See `lem:windows`. -/
theorem windows (F : ℕ → ℝ) (a C : ℝ) (s : ℕ) (hs : 0 < s) (ha : 0 ≤ a)
    (hi : ∀ k < s, F k ≤ C*a^k)
    (ht : ∀ k, F (s+k) ≤ a^s * F k) :
    ∀ k, F k ≤ C*a^k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k s with h|h
    · exact hi k h
    have h' := ih (k-s) (by omega)
    calc
      F k = F (s+(k-s)) := by rw [Nat.add_sub_of_le h]
      _ ≤ a^s * F (k-s) := ht _
      _ ≤ a^s * (C*a^(k-s)) := mul_le_mul_of_nonneg_left h' (pow_nonneg ha _)
      _ = C*a^k := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le h]

/-- Absorb the word factor for a repeated chain at the boundary rate. See `lem:repeat`. -/
theorem repeats (s : ℝ) (a l : ℕ) (hs : 1 ≤ s) (ha : 2 ≤ a) :
    (s^2)^l ≤ s^(a*l) := by
  rw [← pow_mul]
  exact pow_le_pow_right₀ hs (Nat.mul_le_mul_right l ha)

end CycleExpansion
