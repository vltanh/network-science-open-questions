module

public import PrefixTransport.Sharp

@[expose] public section
open Finset
noncomputable section

namespace PrefixTransport

/-- Large margins give an exact test for the cap conditions. See `thm:test`. -/
theorem largeTest (P : Problem) (x : Table) (K : ℝ) (hx : Greedy P x)
    (hk : Large P K) : Nonnegative P x ↔ Regular P := by
  constructor
  · intro hn
    have hr := ((cumulative P).2 x).mp hx
    have hu := (greatest P x hx).1
    apply tight_regular hn
    intro i hi j hj
    obtain ⟨ha, hb⟩ := strict_budgets hn hu hk hi hj
    have eq := hr.2.2 i hi j hj
    rw [total_slab _ _ _ _ ((P.first i).trans (Nat.le_succ i))]
    rcases min_choice (total x i (j + 1) + P.a i)
        (min (total x (i + 1) j + P.b j) (total x (P.g i) (j + 1) + P.cap i j)) with h | h
    · rw [h] at eq
      linarith only [eq, total_row x i (j + 1), ha]
    rw [h] at eq
    rcases min_choice (total x (i + 1) j + P.b j) (total x (P.g i) (j + 1) + P.cap i j)
        with he | he
    · rw [he] at eq
      linarith only [eq, total_col x (i + 1) j, hb]
    rw [he] at eq
    linarith only [eq]
  · intro hc
    refine nonnegative P x hx ⟨?_, ?_⟩ hc
    · intro i hi
      exact hk.1.trans (hk.2.2.1 i hi).le
    · intro j hj
      exact (mul_nonneg (Nat.cast_nonneg _) hk.1).trans (hk.2.2.2 j hj).le

end PrefixTransport
