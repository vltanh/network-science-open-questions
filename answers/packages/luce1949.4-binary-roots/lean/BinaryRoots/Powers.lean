module

public import BinaryRoots.Defs

public section

open Matrix

namespace BinaryRoots

variable {V : Type*} {X Y B : Matrix V V ℝ}

lemma Binary.nonneg (h : Binary X) (i j : V) : 0 ≤ X i j := by
  rcases h.1 i j with e | e <;> simp [e]

variable [Fintype V] [DecidableEq V] {n : ℕ}

private lemma eigen_pow {v : V → ℝ} {c : ℝ} (h : X *ᵥ v = c • v) (k : ℕ) :
    X ^ k *ᵥ v = (c ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

/-- A root acts by the prescribed scalar on each probe, including at eigenvalue zero. -/
theorem probe_action (hn : n ≠ 0) (hX : Binary X) (hB : X ^ n = B)
    {v : V → ℝ} {r : ℝ} (hv : Probe B n v r) : X *ᵥ v = r • v := by
  obtain ⟨hv0, he, hline, hsign⟩ := hv
  have hc : Commute X B := hB ▸ (Commute.refl X).pow_right n
  obtain ⟨c, hec⟩ := hline (X *ᵥ v) (by
    rw [mulVec_mulVec, ← hc.eq, ← mulVec_mulVec, he, mulVec_smul])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  change v i ≠ 0 at hi
  have hp : c ^ n = r ^ n := by
    have h := (eigen_pow hec n).symm
    rw [hB, he] at h
    exact mul_right_cancel₀ hi (congrFun h i)
  suffices c = r by rwa [← this]
  rcases hsign with hodd | ⟨hr, hpos⟩
  · exact hodd.strictMono_pow.injective hp
  · have hci : 0 ≤ c * v i := by
      change 0 ≤ (c • v) i
      rw [← hec]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (hX.nonneg i j) (hpos j))
    exact (pow_left_inj₀ (nonneg_of_mul_nonneg_left hci
      (lt_of_le_of_ne (hpos i) (Ne.symm hi))) hr hn).mp hp

lemma hits_of_root (hn : n ≠ 0) (hX : Binary X) (hB : X ^ n = B) (i : V) :
    Hits B n i (X i) :=
  ⟨hX.2 i, hX.1 i, fun _ _ hv => congrFun (probe_action hn hX hB hv) i⟩

/-- Joint target sums can separate binary rows even when a single probe cannot. -/
theorem power_unique (hn : n ≠ 0) (hX : Binary X) (hY : Binary Y)
    (hx : X ^ n = B) (hy : Y ^ n = B)
    (hs : ∀ i x y, Hits B n i x → Hits B n i y → x = y) : X = Y :=
  Matrix.ext fun i j =>
    congrFun (hs i _ _ (hits_of_root hn hX hx i) (hits_of_root hn hY hy i)) j

end BinaryRoots
