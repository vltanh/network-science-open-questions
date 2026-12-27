module

public import SwitchPaths.Bounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwitchPaths

variable {I X : Type} [Fintype I]

theorem distinct_bound {i j k : I} (h : i ≠ j) (u : k ≠ i) (v : k ≠ j)
    (d : I → ℕ) : d i + d j + d k ≤ ∑ l, d l := by
  have h1 : i ∉ ({j,k} : Finset I) := by simp [h, Ne.symm u]
  have h2 : j ∉ ({k} : Finset I) := by simp [Ne.symm v]
  have b := sum_le_sum_of_subset_of_nonneg (f := d) (subset_univ ({i,j,k} : Finset I))
    (fun _ _ _ => Nat.zero_le _)
  rwa [sum_insert h1, sum_insert h2, sum_singleton, ← add_assoc] at b

theorem take_pair (d : I → ℕ) (t : ℕ) (i j : I) (ne : i ≠ j)
    (pos : 0 < d j) (first : ∀ k, d k ≤ d i) (second : ∀ k, k ≠ i → d k ≤ d j)
    (cap : load d ≤ t+1) :
    ∃ b r, Batch b ∧ d = b + r ∧ load r ≤ t := by
  let b : I → ℕ := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
  have bi : b i = 1 := by simp [b, ne]
  have bj : b j = 1 := by simp [b, Ne.symm ne]
  have sum : (∑ k, b k) = 2 := by simp [b, sum_add_distrib]
  have bits (k : I) : b k ≤ 1 := by
    by_cases p : k = i
    · rw [p, bi]
    · simp [b, p]
      split <;> omega
  have bound (k : I) : b k ≤ d k := by
    by_cases p : k = i
    · rw [p, bi]
      exact pos.trans_le (first j)
    by_cases q : k = j
    · rw [q, bj]
      exact pos
    simp [b, p, q]
  let r := d - b
  have split : d = b + r := funext fun k => (Nat.add_sub_of_le (bound k)).symm
  refine ⟨b, r, ⟨bits, by omega, by omega⟩, split, ?_⟩
  obtain ⟨each, total⟩ := (capacity d _).mp cap
  apply (capacity r _).mpr
  constructor
  · intro k
    change d k - b k ≤ t
    by_cases p : k = i
    · rw [p, bi]
      have := each i
      omega
    by_cases q : k = j
    · rw [q, bj]
      have := each j
      omega
    have := distinct_bound ne p q d
    have := first k
    have := second k p
    omega
  · have eq : (∑ k, d k) = (∑ k, b k) + ∑ k, r k := by
      conv => lhs; rw [split]
      exact sum_add_distrib
    omega

/-- A move reducing the remaining capacity by one time step. See `lem:layer`. -/
theorem layer (d : I → ℕ) (t : ℕ) (pos : d ≠ 0) (cap : load d ≤ t+1) :
    ∃ b r, Batch b ∧ d = b + r ∧ load r ≤ t := by
  obtain ⟨l, hl⟩ := nonempty_count pos
  obtain ⟨i, _, hi⟩ := exists_max_image univ d ⟨l, mem_univ _⟩
  by_cases other : ∃ j, j ≠ i ∧ 0 < d j
  · obtain ⟨j, ne, hj⟩ := other
    obtain ⟨k, hk, maxk⟩ := exists_max_image (univ.erase i) d
      ⟨j, mem_erase.mpr ⟨ne, mem_univ _⟩⟩
    apply take_pair d t i k (Ne.symm (mem_erase.mp hk).1)
      (hj.trans_le (maxk j (mem_erase.mpr ⟨ne, mem_univ _⟩))) _ _ cap
    · exact fun k => hi k (mem_univ _)
    · exact fun x diff => maxk x (mem_erase.mpr ⟨diff, mem_univ _⟩)
  · push Not at other
    let b : I → ℕ := fun k => if k = i then 1 else 0
    let r : I → ℕ := fun k => if k = i then d i - 1 else 0
    have p := hl.trans_le (hi l (mem_univ l))
    have lim := ((capacity d _).mp cap).1 i
    refine ⟨b, r, ?_, ?_, (capacity r _).mpr ?_⟩
    · simp [Batch, b]
      intro k
      split <;> omega
    · funext k
      by_cases e : k = i
      · simp [e, b, r, Nat.add_sub_of_le p]
      · simp [b, r, e, Nat.eq_zero_of_le_zero (other k e)]
    · constructor
      · intro k
        simp only [r]
        split <;> omega
      · simp [r]
        omega

end SwitchPaths
