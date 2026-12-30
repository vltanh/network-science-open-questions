module

public import SparseColours.DifferenceDefs
public import SparseColours.Hitting

/-! Differences of convolutions with a fair coin count. -/

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace SparseColours.Differences

open Real (sqrt)

variable {b k r : ℕ} {M : ℝ}

private lemma heads_prepend (a : Bool) (σ : Fin b → Bool) :
    heads ((Fin.consEquiv (fun _ : Fin (b+1) => Bool)) (a,σ)) =
      (if a then 1 else 0) + heads σ := by
  have h {n : ℕ} (τ : Fin n → Bool) :
      heads τ = ∑ i, if τ i then 1 else 0 := by
    simp only [heads,sum_boole,Nat.cast_id]
  rw [h,h,Fin.sum_univ_succ]
  change (if (Fin.cons (α:=fun _ => Bool) a σ) 0 then 1 else 0) +
    ∑ i : Fin b, (if (Fin.cons (α:=fun _ => Bool) a σ) i.succ then 1 else 0) = _
  simp only [Fin.cons_zero,Fin.cons_succ]

private lemma fair_succ (b : ℕ) (f : ℕ → ℝ) :
    fairMean (b+1) f = (fairMean b (fun i => f (i+1)) + fairMean b f) / 2 := by
  have h (g : Bool → ℝ) : avg g = (g true + g false) / 2 := by
    rw [avg,Fintype.sum_bool,Fintype.card_bool]
    push_cast
    ring
  unfold fairMean
  rw [avg_prepend,h]
  simp only [heads_prepend,ite_true,Bool.false_eq_true,ite_false,zero_add,add_comm 1]

/-- The sum of the independent signs corresponding to a head count. -/
private def signs (b j : ℕ) : ℝ := 2*j - b

private lemma signed_step (b : ℕ) (f : ℕ → ℝ) :
    fairMean (b+1) (fun j => signs (b+1) j * f j) =
      ((b:ℝ)+1)/2 * (fairMean b (fun j => f (j+1)) - fairMean b f) := by
  induction b generalizing f with
  | zero =>
    rw [fair_succ]
    have h (g : ℕ → ℝ) : fairMean 0 g = g 0 := by
      simp [fairMean,heads]
    simp only [h,signs]
    push_cast
    ring
  | succ b ih =>
    have h₁ (j : ℕ) : signs (b+2) (j+1) = signs (b+1) j + 1 := by
      unfold signs
      push_cast
      ring
    have h₀ (j : ℕ) : signs (b+2) j = signs (b+1) j - 1 := by
      unfold signs
      push_cast
      ring
    have he :
        fairMean (b+2) (fun j => signs (b+2) j * f j) =
          ((fairMean (b+1) (fun j => signs (b+1) j * f (j+1)) +
            fairMean (b+1) (fun j => f (j+1))) +
           (fairMean (b+1) (fun j => signs (b+1) j * f j) -
            fairMean (b+1) f)) / 2 := by
      rw [fair_succ]
      simp only [h₁,h₀,add_mul,sub_mul,one_mul,fairMean,avg_add,avg_sub]
    rw [he,ih (fun j => f (j+1)),ih f,fair_succ b f,fair_succ b (fun j => f (j+1))]
    push_cast
    ring

private lemma signs_square (b : ℕ) :
    fairMean (b+1) (fun j => (signs (b+1) j)^2) = (b:ℝ)+1 := by
  have h (j : ℕ) : signs (b+1) (j+1) = signs (b+1) j + 2 := by
    unfold signs
    push_cast
    ring
  simp only [sq]
  rw [signed_step b (signs (b+1))]
  simp only [fairMean,h,avg_add,avg_const]
  ring

/-- Translation by the number of heads in b independent fair flips. -/
def smooth (b : ℕ) (f : ℕ → ℝ) (i : ℕ) := fairMean b fun j => f (i+j)

private lemma smooth_succ (b : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    smooth (b+1) f i = (smooth b f (i+1) + smooth b f i) / 2 := by
  unfold smooth
  rw [fair_succ]
  simp only [Nat.add_right_comm i 1,add_assoc]

private lemma smooth_add (a b : ℕ) (f : ℕ → ℝ) :
    smooth (a+b) f = smooth a (smooth b f) := by
  induction a with
  | zero =>
    rw [zero_add]
    have h (g : ℕ → ℝ) (i : ℕ) : smooth 0 g i = g i := by
      simp [smooth,fairMean,heads]
    exact funext fun i => (h _ _).symm
  | succ a ih =>
    rw [Nat.succ_add]
    funext i
    rw [smooth_succ,smooth_succ,ih]

private lemma smooth_commute (b : ℕ) :
    Function.Commute (smooth b) (fwdDiff (1:ℕ)) := by
  intro f
  funext i
  simp only [smooth,fwdDiff,fairMean,avg_sub,Nat.add_right_comm i 1]

private lemma smooth_bounded (b : ℕ) {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ M) (i : ℕ) :
    |smooth b f i| ≤ M := by
  rw [abs_le]
  exact ⟨(avg_const (A:=Fin b → Bool) (-M)).symm.le.trans
    (avg_le fun σ => (abs_le.mp (hf (i+heads σ))).1),
    (avg_le fun σ => (abs_le.mp (hf (i+heads σ))).2).trans_eq (avg_const _)⟩

/-- One difference is bounded by the standard deviation of a sum of signs. -/
private lemma one_difference (b : ℕ) {f : ℕ → ℝ} (hM : 0 ≤ M) (hf : ∀ i, |f i| ≤ M)
    (i : ℕ) : |fwdDiff 1 (smooth b f) i| ≤ 2 / sqrt ((b:ℝ)+1) * M := by
  have h : (fairMean (b+1) (fun j => signs (b+1) j * f (i+j)))^2 ≤
      ((b:ℝ)+1)*M^2 := by
    refine le_trans (jensen_sq (fun σ : Fin (b+1) → Bool =>
      signs (b+1) (heads σ) * f (i+heads σ))) ?_
    rw [← signs_square b, fairMean, ← avg_mul]
    refine avg_le ?_
    intro σ
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf _) _) (sq_nonneg _)
  rw [signed_step] at h
  have he : fairMean b (fun j => f (i+(j+1))) = smooth b f (i+1) := by
    simp only [smooth,Nat.add_right_comm i 1,add_assoc]
  rw [he] at h
  change (((b:ℝ)+1)/2 * (smooth b f (i+1) - smooth b f i))^2 ≤ _ at h
  have hs : 0 < (b:ℝ)+1 := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,div_pow,Real.sq_sqrt hs.le,fwdDiff]
  rw [div_mul_eq_mul_div,le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ hs
  linarith only [h]

/-- Each difference may use a disjoint block of r of the b coins. -/
lemma block_bound (h : k*r ≤ b) {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (i : ℕ) :
    |(fwdDiff 1)^[k] (smooth b f) i| ≤ (2 / sqrt ((r:ℝ)+1))^k := by
  induction k generalizing b i with
  | zero =>
    rw [iterate_zero_apply,pow_zero]
    exact smooth_bounded _ hf _
  | succ k ih =>
    rw [Nat.succ_mul] at h
    have hr : r+(b-r) = b := Nat.add_sub_of_le (by omega)
    rw [← hr, smooth_add, iterate_succ_apply', ← (smooth_commute r).iterate_right k _, pow_succ']
    exact one_difference r (by positivity) (ih (b:=b-r) (by omega)) i

end SparseColours.Differences
