module

public import DirectedKernels.Rectangle

public section

namespace DirectedKernels.Three

open Finset

private lemma totals {m p u v h j a b t z ℓ ρ c e q g : ℕ}
    (hu : u + h = m) (hv : v + j = m) (ha : 1 ≤ a) (hab : a ≤ b)
    (he : p + t = u + v + e)
    (hl : ℓ + a + b = h + z + t) (hr : ρ + b + a = j + z + t)
    (hc : b * a ≤ c + z + t)
    (hx : 2 * ℓ + c ≤ e) (hy : 2 * ρ + g ≤ e)
    (hg : c ≤ g) (hq : z + q = b)
    (hex : 2 ≤ b → c + 3 * q ≤ g + q * a) :
    2 * m ≤ p + 3 := by
  by_cases hb : 2 ≤ b
  · specialize hex hb
    by_cases h₁ : a = 1
    · subst a
      simp only [Nat.mul_one] at hc hex
      omega
    by_cases h₂ : a = 2
    · subst a
      omega
    have hprod : 2 * a + 2 * b ≤ b * a + 3 := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ a by omega)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ b by omega)
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    omega
  · have hh : a = 1 := by omega
    subst a
    rw [Nat.mul_one] at hc
    omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → Finset V}

private lemma one_direction (h : Within G)
    (hs : size G + 4 ≤ 2 * Fintype.card V)
    (hab : (centers G).card ≤ (centers (rev G)).card) :
    2 * Fintype.card V ≤ size G + 3 := by
  have hr := h.reverse
  have hsr := reverse_small hs
  have h₁ := outside_size hr hsr
  rw [rev_rev, inter_comm (centers (rev G)), ← flip_arcs] at h₁
  have h₂ := outside_count hr hsr
  rw [rev_rev, ← flip_arcs G (high G) (high (rev G))] at h₂
  have h₃ : arcs G (centers G) (centers (rev G)) ≤
      arcs (rev G) (centers (rev G)) (high G) := by
    rw [flip_arcs]
    exact mono_arcs _ (fun _ he => he) (center_high h hs)
  have h₄ : 2 * (high G \ (centers G ∪ centers (rev G))).card +
      arcs G (centers G) (centers (rev G)) ≤ arcs G (high G) (high (rev G)) := by
    exact le_trans (Nat.add_le_add_left (mono_arcs G (fun _ he => he)
      (center_high hr hsr)) _) (outside_count h hs)
  have h₅ := card_inter_add_card_sdiff (centers (rev G)) (centers G)
  rw [inter_comm] at h₅
  apply totals (add_degrees G) (add_degrees (rev G)) (center_nonempty h hs) hab
    (rectangle_size G) (outside_size h hs) h₁ (rectangle h) h₄ h₂ h₃ h₅
  intro hb
  have hx := extra_count hr hsr hb
  rw [rev_rev, ← flip_arcs G (centers G) (centers (rev G))] at hx
  exact hx

/-- Luce's lower bound holds at positive diameter at most three. -/
theorem lower (h : Within G) : 2 * Fintype.card V ≤ size G + 3 := by
  by_contra hh
  have hs : size G + 4 ≤ 2 * Fintype.card V := by omega
  rcases le_total (centers G).card (centers (rev G)).card with he|he
  · exact hh (one_direction h hs he)
  · have ht := one_direction h.reverse (reverse_small hs) (by rwa [rev_rev])
    exact hh (by rwa [rev_size] at ht)

end DirectedKernels.Three
