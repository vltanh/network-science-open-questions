module

public import DelayLayout.Energy
public import DelayLayout.Realization
public import DelayLayout.Passage

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DelayLayout

variable {X I : Type} [Fintype I]

private theorem cost (b : Tests X I) (x : X) {r : Journey}
    {L k J : ℕ} {M : ℝ} (hm : 0 < M) (ha : first r k)
    (hb : first r (k+1)) (hd : jump r L k → rough J M (score b x k)) :
    (L : ℝ) + 1 ≤ ((r.t (k+1) : ℝ) - r.t k) +
      (((L : ℝ)+1) * (512 * M^2 * ((J : ℝ)+1))) * score b x k := by
  by_cases h : r.t (k+1) ≤ r.t k + L
  · have hrough := excursion hm (hd (passage ha hb h))
    have htime : (r.t k : ℝ) ≤ r.t (k+1) := by exact_mod_cast ordered ha hb
    linarith [mul_le_mul_of_nonneg_left hrough (show 0 ≤ (L : ℝ)+1 by positivity)]
  · have htime : (r.t k : ℝ) + L + 1 ≤ r.t (k+1) := by
      exact_mod_cast (Nat.lt_of_not_ge h)
    have hscore := nonnegative b x k
    refine le_add_of_le_of_nonneg (by linarith) ?_
    positivity

private theorem journeySum (b : Tests X I) (x : X) {r : Journey}
    {P L J : ℕ} {M : ℝ} (hm : 0 < M)
    (ht : ∀ k ≤ P, first r k) (hs : 2 * r.t P ≤ (L+1)*P)
    (hd : ∀ k < P, jump r L k → rough J M (score b x k)) :
    (P : ℝ) ≤ 1024 * M^2 * ((J : ℝ)+1) * ∑ k ∈ range P, score b x k := by
  have h := sum_le_sum (s := range P) (fun k hk =>
    cost b x hm (ht k (mem_range.mp hk).le)
      (ht (k+1) (mem_range.mp hk)) (hd k (mem_range.mp hk)))
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_range_sub (fun i => (r.t i : ℝ))] at h
  have hs' : 2 * (r.t P : ℝ) ≤ ((L : ℝ)+1)*P := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show 0 < (L : ℝ)+1 by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) (r.t 0)]

/-- Short journeys with detected jumps require a large test budget. `thm:obstruction` -/
theorem obstruction {X I : Type} [Fintype X] [Fintype I] (b : Tests X I)
    (F : Finset X) (r : X → Journey) {P L J : ℕ} {M : ℝ} (hm : 0 < M)
    (ht : ∀ x ∈ F, ∀ k ≤ P, first (r x) k)
    (hs : ∀ x ∈ F, 2 * (r x).t P ≤ (L+1)*P)
    (hd : ∀ x ∈ F, ∀ k < P, jump (r x) L k → rough J M (score b x k)) :
    (P : ℝ) * F.card ≤ 4096 * (Fintype.card X : ℝ) * (∑ i, b.weight i) *
      M^2 * ((J : ℝ)+1) := by
  have h := sum_le_sum (s := F) fun x hx =>
    journeySum b x hm (ht x hx) (hs x hx) (hd x hx)
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left (budget b F P)
    (show 0 ≤ 1024 * M^2 * ((J : ℝ)+1) by positivity)
  linarith

/-- Quantitative bound for a dense set of starts and a short path to a root. `thm:squareBound` -/
theorem squareBound {X I : Type} [Fintype X] [Fintype I] (b : Tests X I)
    (F : Finset X) (r : X → Journey) {P L J p H : ℕ} {M : ℝ} (hm : 0 < M)
    (hj : 1 ≤ J) (hp : p ≤ 2 * P) (hl : 4 * H ≤ L * p)
    (hf : 0 < F.card) (hx : Fintype.card X ≤ 32 * F.card)
    (hw : ∑ i, b.weight i ≤ 13 * (J : ℝ))
    (ht : ∀ x ∈ F, ∀ k ≤ P, first (r x) k)
    (hs : ∀ x ∈ F, (r x).t P ≤ H)
    (hd : ∀ x ∈ F, ∀ k < P, jump (r x) L k → rough J M (score b x k)) :
    (p : ℝ) ≤ 2^23 * M^2 * (J : ℝ)^2 := by
  have hs' (x) (hx' : x ∈ F) : 2 * (r x).t P ≤ (L+1)*P := by
    have h := hl.trans (Nat.mul_le_mul_left L hp)
    rw [Nat.mul_left_comm L 2 P] at h
    rw [Nat.add_mul, one_mul]
    have := hs x hx'
    omega
  have hmain := obstruction b F r hm ht hs' hd
  have hX : (Fintype.card X : ℝ) ≤ 32 * F.card := by exact_mod_cast hx
  have hJ : (J : ℝ) + 1 ≤ 2 * J := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hj
    linarith
  have hp' : (p : ℝ) ≤ 2 * P := by exact_mod_cast hp
  have hn : 0 ≤ ∑ i, b.weight i := sum_nonneg fun i _ => b.nonneg i
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < F.card by exact_mod_cast hf)
  calc
    (p : ℝ) * F.card ≤ 2 * P * F.card :=
      mul_le_mul_of_nonneg_right hp' (by positivity)
    _ = 2 * ((P : ℝ) * F.card) := by ring
    _ ≤ 2 * (4096 * (Fintype.card X : ℝ) * (∑ i, b.weight i) *
        M^2 * ((J : ℝ)+1)) := mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ ≤ 2 * (4096 * (32 * (F.card : ℝ)) * (13 * (J : ℝ)) * M^2 * (2 * J)) := by
      gcongr
    _ = 6815744 * M^2 * (J : ℝ)^2 * F.card := by ring
    _ ≤ _ := by gcongr; norm_num

end DelayLayout
