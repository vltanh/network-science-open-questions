module

public import VirialSigns.Defs

/-! Tree covers of multi-affine bond polynomials and optimality certificates. -/

@[expose] public section

namespace VirialSigns

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {E : Type*} [DecidableEq E]

private theorem bond_split (S : Finset E) (c : Finset E → ℝ)
    (x : E → ℝ) (e : E) (he : e ∉ S) :
    bondPoly (insert e S) c x =
      (1-x e) * bondPoly S c x +
        x e * bondPoly S (fun T => c T + c (insert e T)) x := by
  unfold bondPoly
  rw [sum_powerset_insert he,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro T hT
  rw [prod_insert (fun ht => he ((mem_powerset.mp hT) ht))]
  ring

/-- It suffices to check the cover on Boolean edge configurations. -/
theorem bond_cover (S : Finset E) (c w : Finset E → ℝ)
    (h : ∀ A ⊆ S, |∑ T ∈ A.powerset, c T| ≤ ∑ T ∈ A.powerset, w T)
    (x : E → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    |bondPoly S c x| ≤ bondPoly S w x := by
  induction S using Finset.induction_on generalizing c w with
  | empty => simpa [bondPoly] using h ∅ (by simp)
  | @insert e S he ih =>
    have hsub := subset_insert e S
    have hxs : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (hsub hi)
    obtain ⟨h₀,h₁⟩ := hx e (mem_insert_self _ _)
    have ho := ih c w (fun A ha => h A (ha.trans hsub)) hxs
    have hi := ih (fun T => c T + c (insert e T)) (fun T => w T + w (insert e T)) (by
      intro A ha
      have hn : e ∉ A := fun hf => he (ha hf)
      simpa only [sum_add_distrib,sum_powerset_insert hn] using
        h (insert e A) (insert_subset_insert e ha)) hxs
    rw [bond_split S c x e he,bond_split S w x e he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg h₀,abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact add_le_add (mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr h₁))
      (mul_le_mul_of_nonneg_left hi h₀)

/-- A nonnegative packing of Boolean configurations bounds the mass of
every cover supported on the admissible subgraphs. -/
theorem cover_dual (S : Finset E) (allowed : Finset E → Prop) (v w y : Finset E → ℝ)
    (h : ∀ A ⊆ S, |v A| ≤ ∑ T ∈ A.powerset, w T)
    (hw : ∀ T ⊆ S, 0 ≤ w T) (hs : ∀ T ⊆ S, w T ≠ 0 → allowed T)
    (hy : ∀ A ⊆ S, 0 ≤ y A)
    (hp : ∀ T ⊆ S, allowed T → ∑ A ∈ S.powerset, (if T ⊆ A then y A else 0) ≤ 1) :
    ∑ A ∈ S.powerset, y A * |v A| ≤ ∑ T ∈ S.powerset, w T := by
  calc
    _ ≤ ∑ A ∈ S.powerset, ∑ T ∈ S.powerset, (if T ⊆ A then y A else 0) * w T := by
      apply sum_le_sum
      intro A ha
      have sub := mem_powerset.mp ha
      have eq : {T ∈ S.powerset | T ⊆ A} = A.powerset := by
        ext T
        simp only [mem_filter,mem_powerset]
        exact ⟨And.right,fun t => ⟨t.trans sub,t⟩⟩
      simp only [ite_mul,zero_mul,← sum_filter,eq,← mul_sum]
      exact mul_le_mul_of_nonneg_left (h A sub) (hy A sub)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro T ht
      have sub := mem_powerset.mp ht
      rw [← sum_mul]
      by_cases hn : w T = 0
      · simp [hn]
      · exact mul_le_of_le_one_left (hw T sub) (hp T sub (hs T sub hn))
/-- Numerical implication of the Taylor bound for a coefficient whose
reference value exceeds one hundredth. -/
theorem stable (B F r d s : ℝ) (hb : 1/100 < B)
    (hd : 0 ≤ d) (hd' : d ≤ 1/265) (hs : s ≤ 1/210000) (hr : -5*d ≤ r)
    (h : |F-B*(1+r)| ≤ 480*s + 520*(1+d)^3*d^2) :
    1/30000 < F := by
  have h₁ : 1/100 * (1-5/265) ≤ B*(1+r) := by
    gcongr
    linarith
  have h₂ : 480*s + 520*(1+d)^3*d^2 ≤
      480*(1/210000:ℝ) + 520*(1+1/265:ℝ)^3*(1/265:ℝ)^2 := by
    gcongr
  linarith only [h₁,h₂,(abs_le.mp h).1]

end

end VirialSigns
