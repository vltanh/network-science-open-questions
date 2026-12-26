module

public import OrderedFlags.Projective

public section

open SimpleGraph OrderedFlags Module

namespace OrderedFlagsChallenge

theorem clique_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (f : Fin n → Flag F V) :
    (flagGraph f).CliqueFree (finrank F V + 1) := by
  exact OrderedFlags.clique_bound f

theorem stream_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] {q D m t : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (hm : q ≤ 2 ^ m) :
    Nat.card {f : Fin t → Flag F V // Consistent f} ≤
      (2 ^ D * q ^ D) ^ (8 * q * m * D) *
      (8 * 2 ^ D * (D + 1)^2 * q ^ D)^t := by
  exact OrderedFlags.stream_bound hq hD hD2 hm

theorem finite_criterion {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] {q D m t n : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (hm : q ≤ 2 ^ m)
    (h : n.choose t * ((2 ^ D * q ^ D) ^ (8 * q * m * D) *
      (8 * 2 ^ D * (D + 1)^2 * q ^ D)^t) <
      ((q ^ D - 1) * q ^ (D - 1)) ^ t) :
    Counterexample (D + 1) t n := by
  exact OrderedFlags.finite_criterion hq hD hD2 hm h

theorem uniform_bound {D m t n : ℕ} (hD : 2 ≤ D) (hm : 0 < m)
    (ht : 16 * 2 ^ m * m ^ 2 * D ≤ t)
    (hn : 2 ^ (8 * D) * n ≤ t * (2 ^ m) ^ (D - 1)) :
    Counterexample (D + 1) t n := by
  exact OrderedFlags.uniform_bound hD hm ht hn

theorem ratio_bound {D t n : ℕ} (hD : 2 ≤ D) (ht : 0 < t)
    (hn : 2 ^ (8 * D) * n * (32 * D * (max 1 (Nat.log 2 (t / D))) ^ 2) ^ (D - 1) ≤
      t ^ D) :
    Counterexample (D + 1) t n := by
  exact OrderedFlags.ratio_bound hD ht hn

theorem distinct_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] {q D n : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (f : Fin n → Flag F V) (hf : Function.Injective f) (hc : Consistent f) :
    18 * n ≤ (65 * D - 94) * q ^ D := by
  exact OrderedFlags.distinct_bound hq hD hD2 f hf hc

theorem line_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] {q D n : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D) (hD2 : 2 ≤ D)
    (f : Fin n → Flag F V) (hf : Function.Surjective f) :
    ¬(flagGraph f).IndepSetFree ((q - 1) * q ^ (D - 1)) := by
  exact OrderedFlags.line_bound hq hD hD2 f hf

theorem projective_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V] [FiniteDimensional F V] {q D n : ℕ}
    (hq : Fintype.card F = q) (hD : finrank F V = D + 1) (hD2 : 2 ≤ D)
    (b : Fin n → V) (a : Fin n → Dual F V)
    (hb : ∀ i, b i ≠ 0) (ha : ∀ i, a i ≠ 0) (h : ∀ i, a i (b i) = 0)
    (hd : ∀ i j, ∀ c d : F, b i = c • b j → a i = d • a j → i = j)
    (hc : ∀ i j, i < j → a i (b j) = 0 → a j (b i) = 0) :
    18 * n * (q - 1)^2 ≤ (65 * D - 94) * (q^(D+1) - 1) * q := by
  exact OrderedFlags.projective_bound hq hD hD2 b a hb ha h hd hc

end OrderedFlagsChallenge
