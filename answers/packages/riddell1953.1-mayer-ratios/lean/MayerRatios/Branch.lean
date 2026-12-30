module

public import MayerRatios.BranchCount
public import MayerRatios.BranchCover
public import MayerRatios.BranchWeight

@[expose] public section

namespace MayerRatios.Fork

open Finset MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ}

abbrev MarkedPair (ι : Type) :=
  Tree ι × {p : Option ι × Option ι // p.1 ≠ p.2}

def forget (p : MarkedPair ι) : Output ι := (p.1,p.2.val)

lemma plan_nonneg (hf : Repulsive f) (hp : 0 ≤ starMass f) (p : Plan ι) : 0 ≤ planCost f p := by
  have point {κ : Type} [Fintype κ] (a : Pointed κ) : 0 ≤ pointCost f a :=
    (a.1.integral_range hf).1
  apply mul_nonneg _ (point p.2.2)
  rcases p.2.1 with a | a | a
  · exact point a.2.1
  · exact point a.2.1
  · exact mul_nonneg (point a.2.1) (mul_nonneg (point a.2.2.2.1) hp)

/-- Choose one reconstruction for each marked tree and sum its upper bound. -/
lemma marked_sum (hd : 0 < d) (hf : Repulsive f) (ι : Type) [Fintype ι] :
    ∑ p : MarkedPair ι, p.1.integralWeight f ≤ ∑ q : Plan ι, planCost f q := by
  have h (p : MarkedPair ι) : ∃ q, reconstruct q = forget p := cover p.1 p.2.property
  choose g hg using h
  have hi : Function.Injective g := by
    intro p q e
    have hc := (hg p).symm.trans ((congrArg reconstruct e).trans (hg q))
    have he := Prod.mk.inj hc
    exact Prod.ext he.1 (Subtype.ext he.2)
  have hp : 0 ≤ starMass f := by unfold starMass; linarith [(initialGrowth hd hf).2.2]
  exact inject_sum g hi _ _ (plan_nonneg hf hp) (fun p => by
      have hu := plan_bound hf (g p)
      rwa [hg] at hu)

lemma pair_total (hf : Repulsive f) (ι : Type) [Fintype ι] :
    ∑ p : MarkedPair ι, p.1.integralWeight f =
      massAt (fun n => (n:ℝ) * c f n) (Fintype.card ι) := by
  rw [Fintype.sum_prod_type]
  have h := distinct_count (Option ι)
  rw [Fintype.card_option] at h
  have e (n : ℕ) : (n+1)*(n+1)-(n+1) = n*(n+1) := by rw [Nat.add_mul,one_mul,Nat.add_sub_cancel]
  rw [e] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,h,← mul_sum,Tree.sum_integral hf,massAt,c,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma normalized (hd : 0 < d) (hf : Repulsive f) (n : ℕ) :
    (n:ℝ) * c f n ≤ convolution (armSeries (c f) (starMass f)) (c f) n := by
  have h := marked_sum hd hf (Fin n)
  rw [pair_total hf,plan_total hf,Fintype.card_fin,massAt,massAt] at h
  exact le_of_mul_le_mul_left h (by positivity)

end
end MayerRatios.Fork

namespace MayerRatios

/-- Keeping the exclusion between the first children at an ordered pair's branch point. -/
theorem pairBranch {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    let c := fun j : ℕ => (j+1:ℝ) * rooted f j
    let α := 2 * (rooted f 2 - 1)
    (n+1:ℝ) * c (n+1) ≤ 2 * convolution c c n +
      α * forward (convolution (convolution c c) c) n := by
  have h := Fork.normalized hd hf (n+1)
  rw [Fork.expand_options,Nat.cast_add,Nat.cast_one] at h
  exact h

end MayerRatios
