module

public import MayerRatios.RodsStepPairs

@[expose] public section

namespace MayerRatios.Rods.Grid

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] {m N : ℕ} {w : ℕ → ℝ}

/-- Among the factors incident to the new site only a rightmost site matters. -/
lemma last_factor (ht : ∑ k ∈ range (m+1), w k = 1)
    {u : ι → ℕ} (hu : bonds m w u ≠ 0) {i : ι} (hi : ∀ j, u j ≤ u i) (hin : u i ≤ N) :
    (∏ j, factor m w (u j) N) = factor m w (u i) N := by
  by_cases h : N-u i ≤ m
  · rw [prod_eq_zero (mem_univ i) (zero_of_near (by omega)),zero_of_near (by omega)]
  refine prod_eq_single_of_mem i (mem_univ i) fun j _ hj => one_of_far ht ?_
  have hs := separation hu hj (hi j)
  omega

lemma average (ht : ∑ k ∈ range (m+1), w k = 1) {u : ι → ℕ} (hu : ∀ i, u i ≤ N) :
    bonds m w u * (∏ i, factor m w (u i) N) =
      ∑ k ∈ range (m+1), w k * prefixWeight m w (N-m-k) u := by
  by_cases hz : bonds m w u = 0
  · simp [prefix_eq,hz]
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have h (k : ℕ) : prefixWeight m w (N-m-k) u = bonds m w u := by
      rw [prefix_eq,ite_eq_left (fun i => isEmptyElim i)]
    simp only [h,← sum_mul,ht,one_mul,prod_of_isEmpty,mul_one]
  | inr hn =>
    obtain ⟨i,_,hi⟩ := exists_max_image univ u univ_nonempty
    rw [last_factor ht hz (fun j => hi j (mem_univ j)) (hu i),factor,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have he : m+1+k ≤ u i-N+(N-u i) ↔ ∀ j, u j < N-m-k := by
      constructor
      · intro h j
        have := hi j (mem_univ j)
        have := hu i
        omega
      intro h
      have := h i
      omega
    simp only [prefix_eq,he]
    split <;> simp [mul_comm]

def marked (m : ℕ) (w : ℕ → ℝ) (N : ℕ) (i : ι) (u : ι → ℕ) :=
  if u i = N then prefixWeight m w (N+1) u else 0

lemma marked_relabel [Fintype κ] (m : ℕ) (w : ℕ → ℝ) (N : ℕ) (e : ι ≃ κ)
    {u : ι → ℕ} {v : κ → ℕ} (he : ∀ i, v (e i) = u i) (i : ι) :
    marked m w N (e i) v = marked m w N i u := by
  rw [marked,marked,he,prefix_relabel m w N.succ e he]

/-- A configuration with positive weight uses the added site at most once. -/
lemma increment (m : ℕ) (w : ℕ → ℝ) (N : ℕ) (u : ι → ℕ) :
    prefixWeight m w (N+1) u - prefixWeight m w N u = ∑ i, marked m w N i u := by
  by_cases h : ∃ i, u i = N
  · obtain ⟨i,hi⟩ := h
    have hn : ¬∀ i, u i < N := fun h => (h i).ne hi
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [prefix_eq m w N,ite_eq_right hn,sub_zero,marked,ite_eq_left hi]
    intro j _ hji
    rw [marked]
    split
    · rename_i hj
      have hz : bonds m w u = 0 := bonds_zero hji (by omega)
      simp [prefix_eq,hz]
    rfl
  have he : (∀ i, u i < N+1) ↔ ∀ i, u i < N := by
    push Not at h
    exact ⟨fun hn i => (lt_of_le_of_ne (Nat.le_of_lt_succ (hn i)) (h i)),
      fun hn i => (hn i).trans N.lt_succ_self⟩
  simp only [prefix_eq,he,sub_self]
  exact (sum_eq_zero fun i _ => ite_eq_right (fun hi => h ⟨i,hi⟩)).symm

/-- Conditioning on the arrival at site N averages over the allowed prefix lengths. -/
lemma marked_option (ht : ∑ k ∈ range (m+1), w k = 1) (N : ℕ) (u : Option ι → ℕ) :
    marked m w N none u =
      if u none = N then ∑ k ∈ range (m+1), w k * prefixWeight m w (N-m-k) (u ∘ some)
      else 0 := by
  rw [marked]
  split
  · rename_i h
    rw [prefix_eq]
    by_cases hu : ∀ j, u j < N+1
    · rw [ite_eq_left hu,bonds_option,h]
      exact average ht fun i => Nat.le_of_lt_succ (hu (some i))
    rw [ite_eq_right hu]
    symm
    refine sum_eq_zero fun k _ => ?_
    have hn : ¬∀ j, (u ∘ some) j < N-m-k := by
      intro hj
      apply hu
      rintro (_ | i)
      · omega
      have hi : u (some i) < N-m-k := hj i
      omega
    rw [prefix_eq,ite_eq_right hn,mul_zero]
  rfl

end
end MayerRatios.Rods.Grid
