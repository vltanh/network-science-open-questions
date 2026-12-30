module

public import SparseColours.DifferenceError

/-! A contrast at a long stride forces a unit difference inside the same interval. -/

@[expose] public section
open Function
noncomputable section

namespace SparseColours.Differences

variable {m s k : ℕ} {ε : ℝ} {f : ℕ → ℝ}

private lemma stride_step (m : ℕ) (hs : 1 ≤ s) (f : ℕ → ℝ) :
    ∃ i, m ≤ i ∧ i+1 ≤ m+s ∧ |fwdDiff s f m| ≤ (s:ℝ) * |fwdDiff 1 f i| := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hz : s = 0
    · subst s
      exact ⟨m,le_rfl,le_rfl,by norm_num⟩
    obtain ⟨i,hmi,his,hi⟩ := ih (by omega)
    have ht : |fwdDiff (s+1) f m| ≤ |fwdDiff 1 f (m+s)| + |fwdDiff s f m| := by
      simp only [fwdDiff,← Nat.add_assoc]
      exact abs_sub_le _ _ _
    rcases le_total |fwdDiff 1 f i| |fwdDiff 1 f (m+s)| with h|h
    · refine ⟨m+s,by omega,by omega,ht.trans ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact add_le_add (hi.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s))) le_rfl
    refine ⟨i,hmi,by omega,ht.trans ?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add hi h

private lemma stride_commute (s : ℕ) :
    Function.Commute (fwdDiff (1:ℕ) : (ℕ → ℝ) → ℕ → ℝ) (fwdDiff s) := by
  intro f
  funext i
  simp only [fwdDiff,Nat.add_right_comm i 1]
  exact sub_sub_sub_comm _ _ _ _

/-- Repeated telescoping retains the location of a large unit difference. -/
lemma stride (m k : ℕ) (hs : 1 ≤ s) (f : ℕ → ℝ) :
    ∃ i, m ≤ i ∧ i+k ≤ m+k*s ∧
      |(fwdDiff s)^[k] f m| ≤ (s:ℝ)^k * |(fwdDiff 1)^[k] f i| := by
  induction k generalizing m f with
  | zero => exact ⟨m,le_rfl,by simp,by simp⟩
  | succ k ih =>
    rw [iterate_succ_apply',Nat.succ_mul]
    obtain ⟨i,hmi,his,hi⟩ := stride_step m hs ((fwdDiff s)^[k] f)
    obtain ⟨j,hij,hjs,hj⟩ := ih i (fwdDiff 1 f)
    rw [(stride_commute s).iterate_right k f] at hi
    refine ⟨j,by omega,by omega,?_⟩
    rw [iterate_succ_apply,pow_succ',mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg s))

private lemma constant_difference (s : ℕ) (hk : 1 ≤ k) :
    (fwdDiff s)^[k] (fun _ : ℕ => (1:ℝ)) = fun _ => 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [iterate_succ_apply']
    by_cases hz : k = 0
    · subst k
      exact fwdDiff_const _ _
    rw [ih (by omega),fwdDiff_const]

/-- The first point is on the low plateau and the rest are on the high plateau. -/
lemma contrast (hk : 1 ≤ k) (h₀ : |f m| ≤ ε) (h₁ : ∀ i, m+s ≤ i → |f i - 1| ≤ ε) :
    1 - 2^k * ε ≤ |(fwdDiff s)^[k] f m| := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [iterate_succ_apply',fwdDiff]
    by_cases hz : k = 0
    · subst k
      rw [iterate_zero_apply,pow_one]
      exact (show 1 - 2*ε ≤ f (m+s) - f m by
        linarith only [(abs_le.mp h₀).2,(abs_le.mp (h₁ _ le_rfl)).1]).trans (le_abs_self _)
    have h := error_bound (s:=s) (k:=k) (m:=m+s) (f:=f) (g:=fun _ => 1)
      (fun i hi _ => h₁ i hi)
    rw [constant_difference s (by omega),sub_zero] at h
    rw [abs_sub_comm]
    refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
    rw [pow_succ]
    linarith only [h,ih (by omega)]

end SparseColours.Differences
