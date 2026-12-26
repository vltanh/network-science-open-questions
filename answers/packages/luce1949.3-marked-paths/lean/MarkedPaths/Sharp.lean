module

public import MarkedPaths.Complete
import Mathlib.Tactic.Ring

public section

namespace MarkedPaths

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A perturbation supported on the largest masks in a layer. -/
private def spike (k : ℕ) (z : ℤ) (S : Finset V) (i j : V) : ℤ :=
  if S.card = k ∧ i ≠ j ∧ i ∉ S ∧ j ∉ S then z else 0

omit [Fintype V] in
private lemma normalize {T U : Finset V → Matrix V V ℤ} {k : ℕ} {z : ℤ}
    (h : ∀ (S : Finset V) (i j : V), S.card ≤ k → i ∉ S → j ∉ S →
      T S i j - U S i j = spike k z S i j)
    (S : Finset V) (i j : V) (hs : S.card ≤ k) :
    lookup T S i j - lookup U S i j = spike k z S i j := by
  unfold lookup
  rw [h _ i j (Finset.card_erase_le.trans (Finset.card_erase_le.trans hs)) (by simp) (by simp)]
  by_cases hi : i ∈ S
  · have hc : ((S.erase i).erase j).card < k :=
      lt_of_le_of_lt Finset.card_erase_le
        (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hi) hs)
    simp [spike, hi, hc.ne]
  rw [Finset.erase_eq_of_notMem hi]
  by_cases hj : j ∈ S
  · have hc : (S.erase j).card < k := lt_of_lt_of_le (Finset.card_erase_lt_of_mem hj) hs
    simp only [spike, hc.ne, hj]
    simp
  rw [Finset.erase_eq_of_notMem hj]

variable (H : ℕ → Matrix V V ℤ)

/-- Each step changes the sign and sums over admissible choices of the next vertex. -/
private lemma advance_gap {T U : Finset V → Matrix V V ℤ} {k N a : ℕ} {z : ℤ}
    (hk : 0 < k) (hw : k ≤ a) (hn : k + (a + 1) ≤ N)
    (h : ∀ (S : Finset V) (i j : V), S.card ≤ k + 1 →
      lookup T S i j - lookup U S i j = spike (k + 1) z S i j)
    (S : Finset V) (i j : V) (hs : S.card ≤ k) :
    lookup (advance (complete V) H N a T) S i j -
      lookup (advance (complete V) H N a U) S i j =
      spike k (-((Fintype.card V - 2 - k : ℕ) : ℤ) * z) S i j := by
  refine normalize (fun S i j hs hi hj => ?_) S i j hs
  by_cases he : S = ∅
  · subst S
    simp [advance, spike, hk.ne]
  have hw' : S.card ≤ a := by omega
  have hn' : S.card + (a + 1) ≤ N := by omega
  simp only [advance, he, hw', hn', ite_false, and_self, ite_true, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij, spike]
  rw [ite_eq_right (by simp [hij, hi, hj]), ite_eq_right (by simp [hij, hi, hj]),
    ← Finset.sum_sub_distrib]
  calc
    _ = ∑ u : V, if u ∈ (insert i (insert j S))ᶜ then
          (if S.card = k then -z else 0) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_sub, sub_sub_sub_comm, h S u j (by omega),
        h (insert i S) u j (by have := Finset.card_insert_le i S; omega)]
      have hlt : S.card ≠ k + 1 := by omega
      simp only [spike, hlt, false_and, ite_false, Finset.card_insert_of_notMem hi,
        Nat.add_right_cancel_iff, Finset.mem_compl, Finset.mem_insert, not_or]
      by_cases heq : S.card = k
      · by_cases hui : u = i
        · subst u
          simp [complete]
        · simp [heq, complete, hui, Ne.symm hui, hj, Ne.symm hij, neg_ite]
      · simp [heq]
    _ = _ := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        Finset.card_compl, Finset.card_insert_of_notMem (by simp [hij, hi]),
        Finset.card_insert_of_notMem hj]
      by_cases heq : S.card = k
      · simp [spike, heq, hij, hi, hj,
          show Fintype.card V - (k + 1 + 1) = Fintype.card V - 2 - k by omega]
      · simp [spike, heq]

private lemma propagate (t r d k : ℕ) (z : ℤ)
    (hk : 0 < k) (hr : k + d = r) (hw : r < t) (hq : t + r + 1 ≤ Fintype.card V)
    (base : ∀ (S : Finset V) (i j : V), S.card = r → i ∉ S → j ∉ S →
      table (complete V) H (t + r) t S i j = if i = j then 0 else z)
    (S : Finset V) (i j : V) (hs : S.card ≤ k) :
    lookup (table (complete V) H (t + r) (t + d)) S i j -
      lookup (cut (complete V) H (t + r) t r d) S i j =
      spike k ((-1) ^ d * ((Fintype.card V - 2 - k).descFactorial d : ℕ) * z) S i j := by
  induction d generalizing k S i j with
  | zero =>
    have he : k = r := by omega
    subst k
    refine normalize (fun S i j _ hi hj => ?_) S i j hs
    by_cases hc : S.card = r
    · simp only [Nat.add_zero, cut, hc, ite_true, Matrix.zero_apply, sub_zero]
      rw [base S i j hc hi hj]
      by_cases hij : i = j <;> simp [spike, hc, hi, hj, hij]
    · simp [cut, hc, spike]
  | succ d ih =>
    rw [← Nat.add_assoc, table, cut, advance_gap H hk (by omega) (by omega)
      (ih (k + 1) (by omega) (by omega)) _ _ _ hs]
    have eq : Fintype.card V - 2 - k = (Fintype.card V - 2 - (k + 1)) + 1 := by omega
    rw [eq, Nat.succ_descFactorial_succ, Nat.cast_mul, pow_succ]
    congr 1
    ring

private lemma assemble_gap {T U : Finset V → Matrix V V ℤ} {z : ℤ} (n : ℕ)
    (h : ∀ (S : Finset V) (i j : V), S.card ≤ 1 →
      lookup T S i j - lookup U S i j = spike 1 z S i j)
    (i j : V) (hij : i ≠ j) :
    assemble (complete V) H n T i j - assemble (complete V) H n U i j =
      ((Fintype.card V - 2 : ℕ) : ℤ) * z := by
  simp only [assemble, Matrix.add_apply, Matrix.of_apply, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  calc
    _ = ∑ u : V, if u ∈ ({i, j} : Finset V)ᶜ then z else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_sub, h _ u j (by simp)]
      by_cases hui : u = i
      · simp [spike, hui]
      · simp [spike, complete, hui, Ne.symm hui, Ne.symm hij]
    _ = _ := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        Finset.card_compl, Finset.card_pair hij]

/-- The exact signed loss from suppressing the largest masks at length t. -/
theorem sharp_loss (t r : ℕ) (hr : 0 < r) (ht : r < t) (hq : t + r + 1 ≤ Fintype.card V)
    (hist : ∀ k ≤ t + r - 1, H k = redundant (complete V) k)
    (i j : V) (hij : i ≠ j) :
    redundant (complete V) (t + r) i j - pruned (complete V) H t r i j =
      (-1) ^ (r - 1) * ((Fintype.card V - 2).descFactorial r : ℕ) *
      (((t - 1).factorial * (Fintype.card V - 2 - r).choose (t - 1 - r) : ℕ) : ℤ) := by
  let z : ℤ := ((t - 1).factorial * (Fintype.card V - 2 - r).choose (t - 1 - r) : ℕ)
  have base (S : Finset V) (u v : V) (hs : S.card = r) (hu : u ∉ S) (hv : v ∉ S) :
      table (complete V) H (t + r) t S u v = if u = v then 0 else z := by
    have h := lookup_correct (complete V) H (t + r) t
      (fun k hk => hist k (by omega)) S u v (by omega)
    rw [lookup, Finset.erase_eq_of_notMem hu, Finset.erase_eq_of_notMem hv] at h
    rw [h]
    by_cases he : u = v
    · subst v
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      simp [paths_diag]
    rw [ite_eq_right he, complete_entry t S u v (by omega) hu hv he (by omega), hs]
  have heq := prediction (complete V) H (t + r - 1) hist
  rw [show t + r - 1 + 1 = t + r by omega] at heq
  rw [heq, predict, show t + r - 1 + 1 = t + r by omega, pruned]
  have h := propagate H t r (r - 1) 1 z (by omega) (by omega) ht hq base
  rw [show t + (r - 1) = t + r - 1 by omega] at h
  rw [assemble_gap H _ h i j hij]
  have desc : (Fintype.card V - 2).descFactorial r =
      (Fintype.card V - 2) * (Fintype.card V - 2 - 1).descFactorial (r - 1) := by
    have decomp := Nat.succ_descFactorial_succ (Fintype.card V - 2 - 1) (r - 1)
    rw [show Fintype.card V - 2 - 1 + 1 = Fintype.card V - 2 by omega,
      show r - 1 + 1 = r by omega] at decomp
    exact decomp
  rw [desc, Nat.cast_mul]
  unfold z
  ring

/-- On the complete digraph suppressing this layer changes every off-diagonal prediction. -/
theorem sharp_ne (t r : ℕ) (hr : 0 < r) (ht : r < t) (hq : t + r + 1 ≤ Fintype.card V)
    (hist : ∀ k ≤ t + r - 1, H k = redundant (complete V) k)
    (i j : V) (hij : i ≠ j) :
    redundant (complete V) (t + r) i j ≠ pruned (complete V) H t r i j := by
  rw [← sub_ne_zero, sharp_loss H t r hr ht hq hist i j hij]
  have hp : 0 < (Fintype.card V - 2).descFactorial r :=
    Nat.descFactorial_pos.mpr (by omega)
  have hc : 0 < (Fintype.card V - 2 - r).choose (t - 1 - r) := Nat.choose_pos (by omega)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.cast_ne_zero.mpr hp.ne'))
    (Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) hc).ne')

end MarkedPaths
