module

public import PacketMix.Scales

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PacketMix

variable {V : Type} [Fintype V]

/-- Bounds averaged at different time scales yield a single decay estimate. See `thm:decay`. -/
theorem decay {V : Type} [Fintype V] (D : ℕ → ℝ) (T : V → ℕ) (J : V → ℕ → ℝ)
    (A K : ℝ) (L k : ℕ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hD : ∀ s, 0 ≤ D s) (hm : Antitone D) (ht : ∀ i, 0 < T i)
    (hd : ∀ s, D s ≤ A * ∑ i, J i s)
    (h : ∀ i s, T i * J i s ≤ ∑ t ∈ range (T i),
      (D s - D (s+t) + K * (D (s+t) - D (s+t+1))))
    (hL : 0 < L) (hB : 2 * A * (∑ i, ((T i : ℝ) + K)) ≤ L) :
    2 ^ k * D (k*L) ≤ D 0 := by
  let b := fun i => A * ((T i : ℝ) + K) / T i
  have tpos (i : V) : 0 < (T i : ℝ) := by exact_mod_cast ht i
  have hb (i : V) : 0 ≤ b i := by
    unfold b
    have := tpos i
    positivity
  have hsum : 2 * (∑ i, b i * T i) ≤ L := by
    have he (i : V) : b i * T i = A * ((T i : ℝ) + K) :=
      div_mul_cancel₀ _ (tpos i).ne'
    simp_rw [he]
    rw [← mul_sum, ← mul_assoc]
    exact hB
  refine iteration D b T L k hb hD hm ?_ hL hsum
  intro s
  apply (hd s).trans
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : (∑ t ∈ range (T i), (D (s+t) - D (s+t+1))) = D s - D (s+T i) := by
    simpa only [Nat.add_assoc, Nat.add_zero] using
      (sum_range_sub' (fun t => D (s+t)) (T i))
  have ht₁ : (∑ t ∈ range (T i), (D s - D (s+t))) ≤
      T i * (D s - D (s+T i)) := by
    calc
      _ ≤ ∑ _ ∈ range (T i), (D s - D (s+T i)) := by
        exact sum_le_sum fun t ht' => sub_le_sub_left
          (hm (Nat.add_le_add_left (mem_range.mp ht').le s)) _
      _ = _ := by simp [mul_sub]
  have hg := h i s
  rw [sum_add_distrib, ← mul_sum, he] at hg
  have hj : T i * J i s ≤ ((T i : ℝ) + K) * (D s - D (s+T i)) := by
    linarith
  unfold b
  rw [div_mul_eq_mul_div, le_div_iff₀ (tpos i)]
  linarith [mul_le_mul_of_nonneg_left hj hA]

end PacketMix
