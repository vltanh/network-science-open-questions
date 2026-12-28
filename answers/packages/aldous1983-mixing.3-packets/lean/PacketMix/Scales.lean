module

public import PacketMix.Occupation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PacketMix

variable {V : Type} [Fintype V]

private lemma window (D : ℕ → ℝ) (hD : ∀ s, 0 ≤ D s) (hm : Antitone D) (t L : ℕ) :
    (∑ s ∈ range L, (D s - D (s+t))) ≤ t * D 0 := by
  have he := sum_range_add D t L
  rw [Nat.add_comm t L, sum_range_add] at he
  have hn : 0 ≤ ∑ s ∈ range t, D (L+s) := sum_nonneg fun i _ => hD _
  have hu : ∑ s ∈ range t, D s ≤ t * D 0 := by
    calc
      _ ≤ ∑ _ ∈ range t, D 0 := sum_le_sum fun i _ => hm (Nat.zero_le i)
      _ = _ := by simp
  rw [sum_sub_distrib, show (∑ s ∈ range L, D (s+t)) =
    ∑ s ∈ range L, D (t+s) from sum_congr rfl fun i _ => by rw [Nat.add_comm i t]]
  linarith

/-- A sum of delays controls the time to reduce a nonincreasing defect. See `lem:scale`. -/
theorem contraction {V : Type} [Fintype V] (D : ℕ → ℝ) (b : V → ℝ) (T : V → ℕ)
    (L : ℕ) (hb : ∀ i, 0 ≤ b i) (hD : ∀ s, 0 ≤ D s) (hm : Antitone D)
    (h : ∀ s, D s ≤ ∑ i, b i * (D s - D (s + T i))) :
    L * D L ≤ (∑ i, b i * T i) * D 0 := by
  calc
    _ = ∑ _ ∈ range L, D L := by simp
    _ ≤ ∑ s ∈ range L, ∑ i, b i * (D s - D (s + T i)) :=
      sum_le_sum fun s hs => (hm (mem_range.mp hs).le).trans (h s)
    _ ≤ _ := by
      rw [sum_comm, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (window D hD hm _ _) (hb i)

/-- Iteration of the delay estimate gives a geometric decrease. See `thm:iterate`. -/
theorem iteration {V : Type} [Fintype V] (D : ℕ → ℝ) (b : V → ℝ) (T : V → ℕ)
    (L k : ℕ) (hb : ∀ i, 0 ≤ b i) (hD : ∀ s, 0 ≤ D s) (hm : Antitone D)
    (h : ∀ s, D s ≤ ∑ i, b i * (D s - D (s + T i)))
    (hL : 0 < L) (hB : 2 * (∑ i, b i * T i) ≤ L) :
    2 ^ k * D (k*L) ≤ D 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let E := fun s => D (k*L + s)
    have he (s : ℕ) : E s ≤ ∑ i, b i * (E s - E (s + T i)) := by
      simpa only [E, Nat.add_assoc] using h (k*L+s)
    have hn (s : ℕ) : 0 ≤ E s := hD _
    have hm' : Antitone E := fun _ _ hij => hm (Nat.add_le_add_left hij _)
    have hu := contraction E b T L hb hn hm' he
    have hl : 0 < (L : ℝ) := by exact_mod_cast hL
    have hd : 2 * E L ≤ E 0 := by
      apply le_of_mul_le_mul_left _ hl
      linarith [mul_le_mul_of_nonneg_right hB (hn 0)]
    rw [Nat.succ_mul, pow_succ, mul_assoc]
    have ht : 2 * D (k * L + L) ≤ D (k * L) := by
      simpa only [E, Nat.add_zero] using hd
    exact (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2^k)).trans ih

end PacketMix
