module

public import SparseColours.SamplingDefs

/-! Propagating the mass of a crossing through independent draws. -/

@[expose] public section

noncomputable section

namespace SparseColours.Correction

variable {S : ℕ → ℕ → ℝ} {P : ℕ → ℝ} {N A : ℝ} {L : ℕ}

/-- The loss in survival from adding a fresh edge before the independent suffix. -/
def gap (S : ℕ → ℕ → ℝ) (k d : ℕ) : ℝ := S k d - S (k+1) d

def atom (P : ℕ → ℝ) (i : ℕ) : ℝ := P (i+1) - P i

/-- The gap recursion has total weight N-1. The missing unit costs at most one
and the change of target from u to v costs at most w times their distance. -/
private lemma propagate {w x y z u v B : ℝ} (hN : 0 < N) (hw : 0 ≤ w)
    (hw' : w+1 ≤ N) (hz : N*z = w*x + (N-(w+1))*y)
    (hx : 0 ≤ x ∧ N * |x-u| ≤ B) (hy : 0 ≤ y ∧ N * |y-v| ≤ B)
    (hv : 0 ≤ v ∧ v ≤ 1) (ha : w * |u-v| + 1 ≤ A) :
    0 ≤ z ∧ N * |z-v| ≤ B + A := by
  have ht := sub_nonneg.mpr hw'
  have hb : 0 ≤ B := (mul_nonneg hN.le (abs_nonneg _)).trans hx.2
  have he : w * |x-u| + (N-(w+1)) * |y-v| ≤ B := by
    apply (mul_le_mul_iff_right₀ hN).mp
    linarith only [mul_le_mul_of_nonneg_left hx.2 hw,
      mul_le_mul_of_nonneg_left hy.2 ht, hb]
  constructor
  · exact nonneg_of_mul_nonneg_right (hz.symm ▸
      add_nonneg (mul_nonneg hw hx.1) (mul_nonneg ht hy.1)) hN
  calc
    N * |z-v| = |w * (x-u) + (N-(w+1)) * (y-v) + (w * (u-v) - v)| := by
      rw [← abs_of_pos hN, ← abs_mul, abs_of_pos hN, mul_sub, hz]
      congr 1
      ring
    _ ≤ |w * (x-u)| + |(N-(w+1)) * (y-v)| + (|w * (u-v)| + |v|) :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_sub _ _))
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg hw, abs_of_nonneg ht, abs_of_nonneg hv.1]
      exact add_le_add he ((add_le_add le_rfl hv.2).trans ha)

/-- A simple prefix followed by independent draws has a fresh-edge gap close
to the simple crossing mass at the combined time. -/
theorem gap_estimate (hN : 0 < N) (hL : (L:ℝ) ≤ N)
    (hs : ∀ k d : ℕ, k < L → N * (S k (d+1) - S (k+1) d) = k * gap S k d)
    (hzero : ∀ k : ℕ, k+1 ≤ L → gap S k 0 = atom P k)
    (hprob : ∀ i, 0 ≤ atom P i ∧ atom P i ≤ 1)
    (hvar : ∀ k i : ℕ, k ≤ i → i+2 ≤ L →
      (k:ℝ) * |atom P i - atom P (i+1)| + 1 ≤ A)
    (k d : ℕ) (h : k+d+1 ≤ L) :
    0 ≤ gap S k d ∧ N * |gap S k d - atom P (k+d)| ≤ d * A := by
  induction d generalizing k with
  | zero =>
    rw [hzero k (by omega)]
    exact ⟨(hprob k).1,by simp⟩
  | succ d ih =>
    have he : N * gap S k (d+1) =
        k * gap S k d + (N-((k:ℝ)+1)) * gap S (k+1) d := by
      have h₁ := hs k d (by omega)
      have h₂ := hs (k+1) d (by omega)
      rw [Nat.cast_succ] at h₂
      unfold gap at h₁ h₂ ⊢
      linarith only [h₁,h₂]
    have hk : (k:ℝ)+1 ≤ N := le_trans (by exact_mod_cast (show k+1 ≤ L by omega)) hL
    have h₂ := ih (k+1) (by omega)
    rw [show k+1+d = k+d+1 by omega] at h₂
    rw [Nat.add_succ,Nat.cast_succ,add_mul,one_mul]
    exact propagate hN (Nat.cast_nonneg k) hk he (ih k (by omega)) h₂
      (hprob _) (hvar k (k+d) (by omega) (by omega))

/-- Summing the prefix replacement identities on a diagonal gives the
triangular coefficient in the correction to the distribution function. -/
theorem diagonal (hN : 0 < N)
    (hs : ∀ k d : ℕ, k < L → N * (S k (d+1) - S (k+1) d) = k * gap S k d)
    {m : ℕ} (hm : m+1 ≤ L) {z E : ℝ}
    (he : ∀ k d : ℕ, k+d = m → 0 ≤ gap S k d ∧ |gap S k d - z| ≤ E) :
    0 ≤ S 0 (m+1) - S (m+1) 0 ∧
    |N * (S 0 (m+1) - S (m+1) 0) - ((m+1).choose 2:ℝ) * z| ≤
      ((m+1).choose 2:ℝ) * E := by
  suffices aux : ∀ t d : ℕ, t+d = m+1 →
      0 ≤ S 0 (m+1) - S t d ∧
      |N * (S 0 (m+1) - S t d) - (t.choose 2:ℝ) * z| ≤ (t.choose 2:ℝ) * E from
    aux (m+1) 0 rfl
  intro t d ht
  induction t generalizing d with
  | zero => simp [show d = m+1 by omega]
  | succ t ih =>
    obtain ⟨ha,hb⟩ := ih (d+1) (by omega)
    obtain ⟨hc,hd⟩ := he t d (by omega)
    have hx := hs t d (by omega)
    constructor
    · have hp : 0 ≤ S t (d+1) - S (t+1) d :=
        nonneg_of_mul_nonneg_right (hx.symm ▸ mul_nonneg (Nat.cast_nonneg t) hc) hN
      linarith only [ha,hp]
    have ht' : ((t+1).choose 2:ℝ) = t + (t.choose 2:ℝ) := by
      rw [Nat.choose_succ_succ t 1,Nat.choose_one_right,Nat.cast_add]
    rw [ht']
    calc
      _ = |t * (gap S t d - z) + (N * (S 0 (m+1) - S t (d+1)) - (t.choose 2:ℝ) * z)| := by
        congr 1
        linarith only [hx]
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg t),add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)) hb

end SparseColours.Correction
