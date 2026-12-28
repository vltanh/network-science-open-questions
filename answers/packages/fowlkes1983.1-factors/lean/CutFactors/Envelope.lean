module

public import CutFactors.Height

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutFactors

variable {V : Type} [Fintype V]

variable {I J : Type} [Fintype I] [Fintype J]

private theorem pack (p : I → ℕ) (t : ℕ) :
    loading p t ≤ weight t (∑ i, p i) := by
  have b (s : Finset I) : ∑ i ∈ s, weight t (p i) ≤ weight t (∑ i ∈ s, p i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (weight_add t 0 0).1
    | @insert x s h ih =>
      rw [sum_insert h, sum_insert h]
      exact (add_le_add (le_refl _) ih).trans (weight_add t _ _).2
  exact b univ

/-- Every contingency table satisfies the corrected envelope bound. See `thm:upper`. -/
theorem envelope_bound {I J : Type} [Fintype I] [Fintype J]
    (M : I → J → ℕ) (N : ℕ) (h : ∀ i, row M i ≤ N) :
    3 * (score M : ℤ) ≤ envelope N (row M) (col M) := by
  have e : 3 * (score M : ℤ) = ∑ t ∈ range N, ∑ i, loading (M i) t := by
    unfold score
    rw [sum_comm (s := range N), Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold pairs loading
    rw [sum_comm (s := range N), Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have b := (single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (h i)
    exact (weight_total (M i j) N (by omega)).symm
  rw [e]
  refine sum_le_sum fun t _ => le_min ?_ ?_
  · exact sum_le_sum fun i _ => pack (M i) t
  · unfold loading
    rw [sum_comm]
    exact sum_le_sum fun j _ => pack (fun i => M i j) t

private theorem cut_loading (p : I → ℕ) (i : I) (a t : ℕ) :
    loading p t + weight t (p i - a) = loading (cut p i a) t + weight t (p i) := by
  have e : ∑ x, (weight t (p x) + if x = i then weight t (p i - a) else 0) =
      ∑ x, (weight t (cut p i a x) + if x = i then weight t (p i) else 0) := by
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x = i <;> simp [cut, h, add_comm]
  simpa [loading, sum_add_distrib] using e

private theorem drop_one (p : I → ℕ) (q : J → ℕ) (i : I) (j : J)
    (hi : ∀ x, p x ≤ p i) (hij : p i ≤ q j) (t : ℕ) :
    min (loading p t) (loading q t) ≤
      (if t+2 ≤ p i then weight t (q j) - weight t (q j - p i) else 0) +
      min (loading (cut p i (p i)) t) (loading (cut q j (p i)) t) := by
  by_cases h : t+2 ≤ p i
  · rw [ite_eq_left h]
    have hp := cut_loading p i (p i) t
    have hq := cut_loading q j (p i) t
    have b := (weight_add t (p i) (q j - p i)).2
    rw [Nat.add_sub_of_le hij] at b
    rw [Nat.sub_self, below t 0 (by omega)] at hp
    omega
  · rw [ite_eq_right h]
    have ep : loading p t = 0 := sum_eq_zero fun x _ => below t _ (by have := hi x; omega)
    have hp : 0 ≤ loading (cut p i (p i)) t :=
      sum_nonneg fun x _ => (weight_add t _ 0).1
    have hq : 0 ≤ loading (cut q j (p i)) t :=
      sum_nonneg fun x _ => (weight_add t _ 0).1
    omega

private theorem weighted_step (p : I → ℕ) (q : J → ℕ) (i : I) (j : J)
    (hi : ∀ x, p x ≤ p i) (hij : p i ≤ q j) (N : ℕ) (hc : p i ≤ N) :
    envelope N p q ≤ 4 * (pair (p i) : ℤ) +
      envelope N (cut p i (p i)) (cut q j (p i)) := by
  have b := sum_le_sum (s := range N) fun t _ => drop_one p q i j hi hij t
  have e : (range N).filter (fun t => t + 2 ≤ p i) = range (p i - 1) := by
    ext t
    simp only [mem_range, mem_filter]
    omega
  rw [sum_add_distrib, ← sum_filter, e, sum_sub_distrib] at b
  have c := height_loss (p i) (q j - p i)
  rw [Nat.add_sub_of_le hij] at c
  exact b.trans (add_le_add c le_rfl)

private theorem swap (p : I → ℕ) (q : J → ℕ) (N : ℕ) :
    envelope N p q = envelope N q p := by
  exact sum_congr rfl fun _ _ => min_comm _ _

/-- Every greedy table captures at least three quarters of the corrected bound. See `thm:better`. -/
theorem greedy_envelope {I J : Type} [Fintype I] [Fintype J]
    (N : ℕ) {p : I → ℕ} {q : J → ℕ} {M : I → J → ℕ} (h : Greedy p q M)
    (hp : ∀ i, p i ≤ N) : envelope N p q ≤ 4 * (score M : ℤ) := by
  induction h with
  | empty =>
    have z (t : ℕ) : weight t 0 = 0 := below _ _ (by omega)
    simp [envelope, loading, z]
  | @step p q M i j hi hj _ _ ih =>
    let a := min (p i) (q j)
    have b : envelope N p q ≤ 4 * (pair a : ℤ) +
        envelope N (cut p i a) (cut q j a) := by
      rcases le_total (p i) (q j) with h|h
      · rw [show a = p i from min_eq_left h]
        exact weighted_step p q i j hi h N (hp i)
      · rw [show a = q j from min_eq_right h, swap p q, swap (cut p i (q j))]
        exact weighted_step q p j i hj h N (h.trans (hp i))
    have low := ih fun x => by
      unfold cut
      split <;> exact le_trans (by first | apply Nat.sub_le | exact le_rfl) (hp _)
    have e := gain M i j a
    unfold a at *
    omega

/-- The corrected bound is sharp on the same pair of size profiles. See `thm:tight`. -/
theorem envelope_sharp :
    envelope 4 ![2,2] ![3,1] = 8 ∧
      ∀ A : Fin 2 → Fin 2 → ℕ, row A = ![2,2] → col A = ![3,1] → score A ≤ 2 := by
  obtain ⟨_, _, _, _, h⟩ := sharp
  exact ⟨by decide, h⟩

end CutFactors
