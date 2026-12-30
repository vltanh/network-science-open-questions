module

public import MayerRatios.GhostPoisson
public import MayerRatios.Angular

@[expose] public section

namespace MayerRatios.Ghost

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {t : ℝ} {A : ℕ → ℕ × ℕ → ℝ} {v : ℕ → ℝ}

def row (t : ℝ) (a : ℕ × ℕ → ℝ) (n : ℕ) := ∑' b, term t a n b

def pooled (A : ℕ → ℕ × ℕ → ℝ) (b : ℕ × ℕ) := ∑' N, A N b

private lemma ite_le_self (p : Prop) [Decidable p] {x : ℝ} (h : 0 ≤ x) :
    (if p then x else 0) ≤ x := by
  split
  exacts [le_rfl,h]

lemma transpose (ht : 0 < t) (ha : ∀ N b, 0 ≤ A N b)
    (hs : ∀ N n, Summable (term t (A N) n))
    (hv : ∀ n, HasSum (fun N => row t (A N) n) (v n)) (c : ℝ) (n : ℕ) :
    HasSum (term t (pooled A) n) (v n) ∧
    HasSum (fun N => rare t c (A N) n) (rare t c (pooled A) n) := by
  let D := fun (N : ℕ) (b : ℕ × ℕ) => term t (A N) n b
  have hp : 0 ≤ Function.uncurry D := fun p => Angular.nonneg ht (ha p.1) n p.2
  have hD := (summable_prod_of_nonneg hp).mpr ⟨fun N => hs N n,(hv n).summable⟩
  have h (b) : (∑' N, D N b) = term t (pooled A) n b := by
    unfold D term pooled
    rw [tsum_mul_right]
  constructor
  · have h₁ : Summable (term t (pooled A) n) := hD.prod_symm.prod.congr h
    rw [← (hv n).tsum_eq]
    apply h₁.hasSum_iff.mpr
    change _ = ∑' N, ∑' b, D N b
    rw [← hD.tsum_comm]
    exact tsum_congr fun b => (h b).symm
  · let E := fun (N : ℕ) (b : ℕ × ℕ) => if (b.2:ℝ) < c*n then D N b else 0
    have hE : Summable (Function.uncurry E) := by
      refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hD
      · exact ite_nonneg (hp p) le_rfl
      · exact ite_le_self _ (hp p)
    apply hE.prod.hasSum_iff.mpr
    change (∑' N, ∑' b, E N b) = _
    rw [← hE.tsum_comm]
    refine tsum_congr fun b => ?_
    by_cases hb : (b.2:ℝ) < c*n
    · simpa only [E,ite_eq_left hb] using h b
    simp only [E,ite_eq_right hb,tsum_zero]

lemma rare_le (ht : 0 < t) {a : ℕ × ℕ → ℝ} (ha : ∀ b, 0 ≤ a b)
    {n : ℕ} (hs : Summable (term t a n)) (c : ℝ) : rare t c a n ≤ row t a n := by
  have h (b) : (if (b.2:ℝ) < c*n then term t a n b else 0) ≤ term t a n b :=
    ite_le_self _ (Angular.nonneg ht ha n b)
  exact (Summable.of_nonneg_of_le (fun b => ite_nonneg (Angular.nonneg ht ha n b) le_rfl)
    h hs).tsum_le_tsum h hs

end
end MayerRatios.Ghost
