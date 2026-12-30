module

public import SparseColours.SamplingDefs
public import SparseColours.Centre

/-! Finite survival sums for the uniform process, including the last possible index. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.RepeatMean

open Occ

variable {N L n q r : ℕ} [NeZero q]

def simpleSuccess (q : ℕ) [NeZero q] (n r m : ℕ) :=
  1 - failureProb (Fin n) q r m

def simpleVar (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ) :=
  variance (fullHit (V:=V) q r)

lemma var_nn (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ) :
    0 ≤ simpleVar V q r := by
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
  exact variance_nonneg _

lemma success_nn (q : ℕ) [NeZero q] (n r m : ℕ) : 0 ≤ simpleSuccess q n r m :=
  sub_nonneg.mpr (failure_bounds _ _ _ _).2

private lemma through_hit (w : ℕ → ℝ) (k : ℕ) (h : k ≤ N+1) :
    (∑ m ∈ range (N+1), w m * (1 - if (k:ℝ) ≤ m then 1 else 0)) =
      ∑ m ∈ range k, w m := by
  rw [← sum_subset (f:=fun m => w m * (1 - if (k:ℝ) ≤ m then 1 else 0))
    (range_mono h) (by
      intro i _ hi
      have hk : k ≤ i := le_of_not_gt (fun ht => hi (mem_range.mpr ht))
      simp [hk])]
  exact sum_congr rfl fun i hi => by simp [(mem_range.mp hi).not_ge]

private lemma sum_success (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)
    (w : ℕ → ℝ) (F : ℝ → ℝ) (hw : ∀ k : ℕ, ∑ m ∈ range k, w m = F k) :
    (∑ m ∈ range (lengthAll V+1), w m * (1 - failureProb V q r m)) =
      avg (fun ω : Fresh V (lengthAll V) => F (fullHit q r ω)) := by
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=V) le_rfl)
  have h (ω : Fresh V (lengthAll V)) : F (fullHit q r ω) =
      ∑ m ∈ range (lengthAll V+1), w m * (1 - if fullHit q r ω ≤ m then 1 else 0) := by
    obtain ⟨k,hk⟩ := total_nat q r 0 ω.val
    have ht : k ≤ lengthAll V+1 := by
      apply Nat.cast_le (α:=ℝ) |>.mp
      rw [Nat.cast_succ,← hk]
      exact (length_le (feasible_anti q r) _ _).trans (mul_le_of_le_one_right
        (by positivity) (by unfold feasible; split <;> norm_num))
    rw [fullHit,hk,through_hit w k ht,hw]
  simp only [h,avg_sum,mul_avg,avg_sub,avg_const]
  rfl

private lemma survival_identities (q : ℕ) [NeZero q] (n r : ℕ) :
    (∑ m ∈ range (n.choose 2+1), simpleSuccess q n r m) = meanAt q n r ∧
    (∑ m ∈ range (n.choose 2+1), (m:ℝ) * simpleSuccess q n r m) =
      (simpleVar (Fin n) q r + meanAt q n r ^ 2 - meanAt q n r) / 2 := by
  have h₁ := sum_success (Fin n) q r (fun _ => 1) id (by simp)
  have h₂ := sum_success (Fin n) q r (fun m => (m:ℝ)) (fun x => (1/2)*(x^2-x)) (by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,Nat.cast_succ]
      ring)
  simp only [one_mul,id, mul_avg, avg_sub] at h₁ h₂
  rw [mean_full]
  unfold simpleSuccess simpleVar variance simpleMean
  simp only [lengthAll, Fintype.card_fin] at h₁ h₂ ⊢
  refine ⟨h₁,h₂.trans ?_⟩
  unfold fullHit
  ring

private lemma tail_sum {f : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hL : L ≤ N)
    (hf : ∀ m : ℕ, L ≤ m → m ≤ N → |f m| ≤ b) :
    |(∑ m ∈ range (N+1), f m) - ∑ m ∈ range (L+1), f m| ≤ ((N:ℝ)+1)*b := by
  rw [← sum_sdiff_eq_sub (range_mono (Nat.succ_le_succ hL))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ b ?_).trans ?_)
  · intro m hm
    simp only [mem_sdiff,mem_range] at hm
    exact hf m (by omega) (by omega)
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hb
    exact_mod_cast (card_le_card sdiff_subset).trans_eq (card_range _)

/-- Errors in the first and second survival sums after stopping at L. -/
lemma simple_moments (hL : L ≤ n.choose 2) (q : ℕ) [NeZero q] (r : ℕ) :
    let g := simpleSuccess q n r
    let N : ℝ := n.choose 2
    |meanAt q n r - ∑ m ∈ range (L+1), g m| ≤ (N+1) * g L ∧
    |(simpleVar (Fin n) q r + meanAt q n r ^ 2 - meanAt q n r) / 2 -
      ∑ m ∈ range (L+1), (m:ℝ) * g m| ≤ N * ((N+1) * g L) := by
  intro g N
  have h (m : ℕ) (hm : L ≤ m) : |g m| ≤ g L := by
    rw [abs_of_nonneg (success_nn _ _ _ _)]
    exact sub_le_sub_left (failure_mono q (Fin n) r hm) _
  obtain ⟨h₁,h₂⟩ := survival_identities q n r
  rw [← h₂,← h₁]
  refine ⟨tail_sum (success_nn _ _ _ _) hL (fun m hm _ => h m hm),?_⟩
  rw [mul_left_comm]
  apply tail_sum (mul_nonneg (Nat.cast_nonneg _) (success_nn _ _ _ _)) hL
  intro m hm hn
  rw [abs_mul,Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr hn) (h m hm) (abs_nonneg _) (Nat.cast_nonneg _)

end SparseColours.RepeatMean
