module

public import MayerRatios.BranchCodes

@[expose] public section

namespace MayerRatios.Fork

open Finset MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ}

/-- Unnormalized mass for a series at a specified label set size. -/
def massAt (h : ℕ → ℝ) (n : ℕ) := (n.factorial:ℝ) * h n

def c (f : Space d → ℝ) (n : ℕ) := (n+1:ℝ) * rooted f n

def atom (j : ℕ) (a : ℝ) (n : ℕ) := if n = j then a else 0

lemma distinct_count (ι : Type) [Fintype ι] [DecidableEq ι] :
    Fintype.card {p : ι × ι // p.1 ≠ p.2} = Fintype.card ι * Fintype.card ι - Fintype.card ι := by
  have e : (univ.filter (fun p : ι × ι => p.1 ≠ p.2)) = (univ : Finset ι).offDiag := by
    ext p
    simp
  rw [Fintype.card_subtype,e,offDiag_card,card_univ]

lemma stem_count (ι : Type) [Fintype ι] :
    ∑ _p : Stem ι, (1:ℝ) = massAt (atom 1 1) (Fintype.card ι) := by
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_subtype]
  by_cases e : Fintype.card ι = 1 <;> simp [e,massAt,atom]

lemma twins_count (ι : Type) [Fintype ι] (a : ℝ) :
    ∑ _p : Twins ι, a = massAt (atom 2 a) (Fintype.card ι) := by
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_subtype]
  by_cases e : Fintype.card ι = 2
  · have h := distinct_count ι
    rw [Fintype.card_subtype,e] at h
    norm_num [e,h,massAt,atom,Nat.factorial]
  · simp [e,massAt,atom]

lemma marked_count (hf : Repulsive f) (ι : Type) [Fintype ι] :
    ∑ p : Pointed ι, pointCost f p = massAt (c f) (Fintype.card ι) := by
  rw [Fintype.sum_prod_type]
  simp only [pointCost,sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_add,
    Nat.cast_one,← mul_sum,Tree.sum_integral hf,massAt,c]
  ring

lemma choose_mass {n k : ℕ} (hk : k ≤ n) (a b : ℕ → ℝ) :
    (n.choose k) • (massAt a k * massAt b (n-k)) =
      (n.factorial:ℝ) * (a k * b (n-k)) := by
  have h : (n.choose k:ℝ)*k.factorial*(n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [nsmul_eq_mul,←h,massAt,massAt]
  ring

/-- Allocating the labels to independent pieces yields the Cauchy product. -/
lemma allocate (X Y : Finset ι → Type) [∀ U, Fintype (X U)] [∀ U, Fintype (Y U)]
    (x : ∀ U, X U → ℝ) (y : ∀ U, Y U → ℝ) (a b : ℕ → ℝ)
    (hx : ∀ U, ∑ p, x U p = massAt a (Fintype.card (Branch U)))
    (hy : ∀ U, ∑ p, y U p = massAt b (Fintype.card (Trunk U))) :
    ∑ p : Σ U, X U × Y U, x p.1 p.2.1 * y p.1 p.2.2 =
      massAt (convolution a b) (Fintype.card ι) := by
  let n := Fintype.card ι
  let g := fun k => massAt a k * massAt b (n-k)
  have h (U : Finset ι) : ∑ p : X U × Y U, x U p.1 * y U p.2 = g U.card := by
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum,←sum_mul,hx,hy]
    unfold g n
    rw [Fintype.card_subtype_compl (fun i => i ∈ U),Fintype.card_coe]
  rw [Fintype.sum_sigma,sum_congr rfl (fun U _ => h U),← powerset_univ,
    sum_powerset_apply_card,card_univ,massAt,convolution,mul_sum]
  exact sum_congr rfl fun k hk => choose_mass (Nat.le_of_lt_succ (mem_range.mp hk)) a b

end
end MayerRatios.Fork
