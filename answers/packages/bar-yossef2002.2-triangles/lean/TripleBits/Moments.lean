module

public import TripleBits.Graph

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TripleBits


open scoped BigOperators

variable {I : Type} [Fintype I]

private def flip (i : I) (y : Signs I) : Signs I := fun j => if j = i then !(y j) else y j

omit [Fintype I] in
private lemma invol (i : I) : Function.Involutive (flip i) := by
  intro y
  ext j
  by_cases hj : j = i <;> simp [flip,hj]

private lemma symmetry (a : I → ℝ) (s : Finset I) (i : I) (hi : i ∉ s)
    (f : ℝ → ℝ) :
    (𝔼 y, f (linear a (insert i s) y)) =
      𝔼 y, f (linear a s y - a i * sign (y i)) := by
  apply Fintype.expect_equiv ((invol i).toPerm (flip i))
  intro y
  have r : linear a s (flip i y) = linear a s y := by
    refine sum_congr rfl ?_
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [flip,ne]
  have neg : sign (flip i y i) = -sign (y i) := by
    simp only [flip,ite_true,sign]
    cases y i <;> norm_num
  change f _ = f (linear a s (flip i y) - a i * sign (flip i y i))
  rw [r,neg]
  congr 1
  rw [linear,sum_insert hi,linear]
  ring

/-- Exact second moment and fourth moment bound for independent signs. See `lem:linear`. -/
theorem linearMoments {I : Type} [Fintype I] (a : I → ℝ) (s : Finset I) :
    (𝔼 y, (linear a s y)^2) = ∑ i ∈ s, (a i)^2 ∧
    (𝔼 y, (linear a s y)^4) ≤ 3 * (∑ i ∈ s, (a i)^2)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [linear]
  | @insert i s hi ih =>
    have eq2 := symmetry a s i hi (fun t => t^2)
    have eq4 := symmetry a s i hi (fun t => t^4)
    have plus2 : (𝔼 y, ((linear a (insert i s) y)^2 +
        (linear a s y - a i * sign (y i))^2)) =
        𝔼 y, (2 * (linear a s y)^2 + 2 * (a i)^2) := by
      apply expect_congr rfl
      intro y _
      simp only [linear,sum_insert hi,sign]
      cases y i <;> simp <;> ring
    have plus4 : (𝔼 y, ((linear a (insert i s) y)^4 +
        (linear a s y - a i * sign (y i))^4)) =
        𝔼 y, (2 * (linear a s y)^4 + 12 * (a i)^2 * (linear a s y)^2 + 2 * (a i)^4) := by
      apply expect_congr rfl
      intro y _
      simp only [linear,sum_insert hi,sign]
      cases y i <;> simp <;> ring
    simp only [expect_add_distrib,← mul_expect, Fintype.expect_const] at plus2 plus4
    rw [sum_insert hi]
    constructor <;> linarith [ih.1,ih.2, congrArg (fun t => (a i)^2 * t) ih.1,
      show 0 ≤ (a i)^4 by positivity]

private lemma mix (a b : I → ℝ) :
    (𝔼 z, linear a univ z ^ 2 * linear b univ z ^ 2) ≤
    3 * (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := by
  have ca := (linearMoments a univ).2
  have cb := (linearMoments b univ).2
  have q := expect_mul_sq_le_sq_mul_sq univ (fun z => linear a univ z ^ 2)
    (fun z => linear b univ z ^ 2)
  simp only [← pow_mul,show 2*2=4 by decide] at q
  apply le_of_sq_le_sq _ (by positivity)
  exact q.trans ((mul_le_mul ca cb (by positivity) (by positivity)).trans (by apply le_of_eq; ring))

private lemma querySum (f : Query I → ℝ) :
    (𝔼 q, f q) = 𝔼 z, 𝔼 y, f (y,z) := by
  rw [← univ_product_univ, expect_product,expect_comm]

/-- The bilinear query has bounded fourth moment relative to its second moment. See `thm:moments`. -/
theorem moments {I : Type} [Fintype I] (a : I → I → ℝ) :
    (𝔼 q, (form a q)^2) = normSq a ∧ (𝔼 q, (form a q)^4) ≤ 9 * (normSq a)^2 := by
  rw [querySum,querySum (I := I) (f := fun q => form a q ^ 4)]
  constructor
  · unfold form normSq
    simp only [(linearMoments _ univ).1]
    rw [expect_sum_comm]
    exact sum_congr rfl fun i _ => (linearMoments (a i) univ).1
  · let h := fun i => ∑ j, a i j ^ 2
    let t := fun (z : Signs I) i => linear (a i) univ z ^ 2
    calc
      _ ≤ 𝔼 z, 3 * (∑ i, t z i)^2 :=
        expect_le_expect fun z _ => (linearMoments (fun i => linear (a i) univ z) univ).2
      _ = 3 * ∑ i, ∑ j, 𝔼 z, t z i * t z j := by
        simp only [← mul_expect,sq (∑ _i, _),sum_mul,mul_sum,expect_sum_comm]
        exact sum_comm
      _ ≤ 3 * ∑ i, ∑ j, 3 * h i * h j := by
        gcongr with i _ j _
        exact mix (a i) (a j)
      _ = _ := by
        change _ = 9 * (∑ i, h i)^2
        simp only [← mul_sum, ← sum_mul]
        ring

end TripleBits
