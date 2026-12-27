module

public import MatchingRatio.Row

@[expose] public section

open Matrix Finset

namespace MatchingRatio.Linear

variable {I : Type*} [DecidableEq I] [Fintype I]

omit [DecidableEq I] in
theorem encode {δ : ℝ} {m : I} {x : I → ℝ}
    (p : 0 ≤ δ) (big : degree (Fintype.card I) * δ < x m)
    (box : ∀ i, -δ ≤ x i ∧ x i ≤ x m) :
    ∃ f : I → ℕ, 0 < f m ∧ (∀ i, f i ≤ f m) ∧ (∀ i, x i = x m → f i = f m) ∧
      (∀ a b, f a + f b < f m → x a + x b + δ < x m) ∧
      (∀ a b, f m < f a + f b → x m + δ < x a + x b) ∧
      (∀ a b c e, f c + f e < f a + f b → x c + x e + δ < x a + x b) := by
  classical
  obtain ⟨d,ne,s⟩ := preserve p big
  have low (i : I) : 0 ≤ d i := by
    have h := s none none (some i) none
    simp [atZero] at h
    exact h (by linarith [(box i).1])
  have hi (i : I) : d i ≤ d m := by
    have h := s (some i) none (some m) none
    simp [atZero] at h
    exact h ((box i).2.trans (le_add_of_nonneg_right p))
  have pos : 0 < d m := by
    by_contra! a
    exact ne (funext fun i => le_antisymm ((hi i).trans a) (low i))
  refine ⟨fun i => (d i).toNat,?_⟩
  dsimp only
  refine ⟨by omega,fun i => by have := hi i; omega,?_,?_,?_,?_⟩
  · intro i e
    have h := s (some m) none (some i) none
    simp [atZero] at h
    rw [le_antisymm (hi i) (h (by linarith))]
  · intro a b l
    have h := s (some m) none (some a) (some b)
    simp [atZero] at h
    exact lt_of_not_ge fun z => by have := h z; omega
  · intro a b l
    have h := s (some a) (some b) (some m) none
    simp [atZero] at h
    exact lt_of_not_ge fun z => by have := h z; have := low a; have := low b; omega
  intro a b c e l
  have h := s (some a) (some b) (some c) (some e)
  simp [atZero] at h
  exact lt_of_not_ge fun z => by have := h z; have := low a; have := low b; omega

end MatchingRatio.Linear
