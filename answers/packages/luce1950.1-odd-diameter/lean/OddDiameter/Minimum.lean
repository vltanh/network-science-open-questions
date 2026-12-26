module

public import OddDiameter.TriangleCase

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search Short

/-- The flower size with the saving at a subdivided triangle. -/
def oddMinimum (k m : ℕ) :=
  m + (m-3)/k - if k%3 = 0 ∧ m = 4*k+3 then 1 else 0

omit [Fintype V] in
lemma last_run (x : V) (hn : ¬ HasRun G k) :
    ∃ s < k, HasRun G s ∧ ¬ HasRun G (s+1) := by
  induction k with
  | zero => exact False.elim (hn ⟨x, x, .stop _⟩)
  | succ k ih =>
    by_cases h : HasRun G k
    · exact ⟨k, by omega, h, hn⟩
    obtain ⟨s, hs, he⟩ := ih h
    exact ⟨s, by omega, he⟩

lemma bad_case (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hm : 2*k+1 < Fintype.card V)
    (hp : size G < Fintype.card V + (Fintype.card V - 3)/k) :
    ∃ s t, Case G k s t ∧ ∃ b, Terminal G s b := by
  have he := excess_size h.enlarge
  have ha : k*excess G+k+2 < Fintype.card V := by
    by_contra! hh
    have hd : (Fintype.card V-3)/k ≤ excess G := by
      apply (Nat.div_le_iff_le_mul (by omega : 0 < k)).mpr
      rw [Nat.mul_comm]
      omega
    omega
  have hn : ¬ HasRun G k := fun h' => (not_le.mpr ha) (long_run hk h hm h')
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨s, hs, ⟨x, b, hr⟩, ht⟩ := last_run u hn
  have h₁ : 1 ≤ s := by
    by_contra! hh
    rw [show s = 0 by omega] at ht
    have hb : ∀ v, Branch G v := by
      intro v
      by_contra hu
      obtain ⟨z, hz⟩ := h.singleton hu
      exact ht ⟨v, z, .step hz (.stop _)⟩
    have hd : Fintype.card V ≤ excess G := by
      rw [← card_univ, card_eq_sum_ones]
      apply sum_le_sum
      intro v _
      have := hb v
      unfold Branch at this
      unfold load
      omega
    have := Nat.mul_le_mul_right (excess G) (show 1 ≤ k by omega)
    omega
  exact ⟨s, 2*k+1-2*s, ⟨h₁, by omega, by omega, h, ht, ha⟩, b, x, hr⟩

theorem below_flower (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hm : 2*k+1 < Fintype.card V)
    (hp : size G < Fintype.card V + (Fintype.card V - 3)/k) :
    k%3 = 0 ∧ Fintype.card V = 4*k+3 ∧ size G = Fintype.card V+3 := by
  obtain ⟨s, t, C, b, hb⟩ := bad_case hk h hm hp
  obtain ⟨hc, hd, hs⟩ := short_exception C hb
  have := excess_size h.enlarge
  exact ⟨hc, hd, by omega⟩

lemma exception_size (hk : 2 ≤ k) (h : k%3 = 0) {m : ℕ} (hm : m = 4*k+3) :
    (m-3)/k = 4 ∧ oddMinimum k m = m+3 := by
  have he : (m-3)/k = 4 := by
    rw [hm, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
  exact ⟨he, by rw [oddMinimum, ite_eq_left (And.intro h hm), he]; omega⟩

theorem minimum_lower (hk : 2 ≤ k) (h : Budget G (2*k+1)) (hm : 2*k+1 < Fintype.card V) :
    oddMinimum k (Fintype.card V) ≤ size G := by
  by_cases hp : size G < Fintype.card V + (Fintype.card V-3)/k
  · obtain ⟨hc, hd, hs⟩ := below_flower hk h hm hp
    rw [(exception_size hk hc hd).2, hs]
  unfold oddMinimum
  omega

end OddDiameter
