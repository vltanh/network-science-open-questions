module

public import PriceSample.Infinite

@[expose] public section
open Set Function Topology Filter
open scoped Classical
noncomputable section

namespace PriceSample


variable {m : ℕ} {g : ℕ → ℝ} {a b : ℝ}

private lemma pivot (hm : 0 < m)
    (dec : ∀ i k, i < k → k < m → g i < 0 → g k ≤ 0) :
    ∃ A : ℕ, A < m ∧ ∀ i, i < m → 0 ≤ ((A:ℝ)-i)*g i := by
  have h : ∃ i : ℕ, g i < 0 ∨ m ≤ i+1 := ⟨m-1, Or.inr (by omega)⟩
  let A := Nat.find h
  have le : A ≤ m-1 := Nat.find_min' h (Or.inr (by omega) : g (m-1) < 0 ∨ m ≤ m-1+1)
  refine ⟨A, by omega, fun i hi => ?_⟩
  rcases lt_trichotomy i A with e | e | e
  · have hi' := Nat.find_min h e
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast e.le)) (le_of_not_gt (fun h' =>
      hi' (Or.inl h')))
  · simp [e]
  · have hA : g A < 0 ∨ m ≤ A + 1 := Nat.find_spec h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast e.le))
      (dec A i e hi (hA.resolve_right (by omega)))

lemma second_pos (hm : 0 < m)
    (dec : ∀ i k, i < k → k < m → g i < 0 → g k ≤ 0)
    (endpos : 0 < g m) (above : ∀ i, m < i → g i = 0)
    (s : HasSum g a) (ha : a ≤ 0)
    (t : HasSum (fun i : ℕ => (i:ℝ) * g i) 0)
    (u : HasSum (fun i : ℕ => (i:ℝ)*(i-1) * g i) b) : 0 < b := by
  obtain ⟨A,hA,h⟩ := pivot hm dec
  let B := (m:ℝ)-1/2
  have hB : 0 < B := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    dsimp [B]
    linarith
  have z : HasSum (fun i : ℕ => ((A:ℝ)-i)*(B-i)*g i)
      (b + (1-A-B)*0 + (A:ℝ)*B*a) := by
    refine ((u.add (t.mul_left (1-A-B))).add (s.mul_left ((A:ℝ)*B))).congr_fun fun i => ?_
    ring
  have k : 0 < ((A:ℝ)-m)*(B-m)*g m :=
    mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (by exact_mod_cast hA)) (by dsimp [B]; linarith))
      endpos
  have h0 (i : ℕ) : 0 ≤ ((A:ℝ)-i)*(B-i)*g i := by
    rcases lt_trichotomy i m with lt | eq | gt
    · rw [mul_right_comm]
      have hi : (i:ℝ)+1 ≤ m := by exact_mod_cast lt
      exact mul_nonneg (h i lt) (by dsimp [B]; linarith)
    · exact eq ▸ k.le
    · simp [above i gt]
  have hz := positive_sum z h0 m k
  linarith only [hz, mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg A) hB.le) ha]

end PriceSample
