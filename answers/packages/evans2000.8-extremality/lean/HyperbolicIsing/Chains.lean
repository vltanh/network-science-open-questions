module

public import HyperbolicIsing.Reveal

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HyperbolicIsing

variable {V : Type}

/-- Compare the cost of any path with its endpoint value. See `lem:visual`. -/
theorem visual (r : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hd : ∀ i, r i i = 0) (hm : Monotone L)
    (he : ∀ i, r i (i+1) ≤ L (i+1) - L i)
    (ht : ∀ i j k l, r i l ≤ 2 * max (r i j) (max (r j k) (r k l)))
    (m n : ℕ) (hmn : m ≤ n) : r m n ≤ 2 * (L n - L m) := by
  suffices aux : ∀ k a b : ℕ, b-a = k → a ≤ b → r a b ≤ 2 * (L b - L a) from
    aux _ m n rfl hmn
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b hab hle
    by_cases h : a = b
    · subst b
      rw [hd]; simp
    have ex : ∃ i, a ≤ i ∧ L a + L b ≤ 2 * L (i+1) := by
      refine ⟨b-1,by omega,?_⟩
      rw [show b-1+1 = b by omega]
      linarith [hm hle]
    let i := Nat.find ex
    have hi : a ≤ i ∧ L a + L b ≤ 2 * L (i+1) := Nat.find_spec ex
    have hu : i ≤ b-1 := by
      apply Nat.find_min' ex
      refine ⟨by omega,?_⟩
      rw [show b-1+1 = b by omega]
      linarith [hm hle]
    have hl : 2 * L i ≤ L a + L b := by
      by_cases hlo : i = a
      · rw [hlo]
        linarith [hm hle]
      have ht' := Nat.find_min ex (show i-1 < Nat.find ex from
        show i-1 < i by omega)
      push Not at ht'
      have hn := ht' (by omega)
      rw [show i-1+1 = i by omega] at hn
      exact hn.le
    have h₁ := ih (i-a) (by omega) a i rfl hi.1
    have h₂ := ih (b-(i+1)) (by omega) (i+1) b rfl (by omega)
    refine (ht a i (i+1) b).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    apply max_le
    · linarith
    · apply max_le
      · linarith [he i,hm hi.1,hm (show i+1 ≤ b by omega)]
      · linarith [hi.2]

end HyperbolicIsing
