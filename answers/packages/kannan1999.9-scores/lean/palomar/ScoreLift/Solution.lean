module

public import ScoreLift.Count

public section
open Finset
open ScoreLift
open scoped Classical BigOperators

namespace ScoreLiftChallenge

theorem orbit {G V : Type} [AddGroup G] [Fintype V] {p a : ℕ} [Fact p.Prime]
    (size : Nat.card G = p^a) (s : V → ℕ) (τ : G → V → V)
    (zero : ∀ x, τ 0 x = x) (comp : ∀ g h x, τ (g+h) x = τ h (τ g x))
    (preserve : ∀ g x, s (τ g x) = s x) :
    Nat.card (Fiber s) ≡ Nat.card (Fixed s τ) [MOD p] := by
  exact ScoreLift.orbit size s τ zero comp preserve

theorem cycleDegree {n : ℕ} [NeZero n] (D : Cyclic n) (a : Fin n) :
    (∑ b, (D.val (b-a)).toNat) = half n := by
  exact ScoreLift.cycleDegree D a

theorem cycleCount {n : ℕ} [NeZero n] (odd : Odd n) :
    Nat.card (Cyclic n) = 2^half n := by
  exact ScoreLift.cycleCount odd

theorem regularCount {p n k : ℕ} [Fact p.Prime] [NeZero n]
    (size : n = p^k) (odd : Odd n) :
    Nat.card (Fiber (regular n)) ≡ 2^half n [MOD p] := by
  exact ScoreLift.regularCount size odd

theorem rowsForced {m : ℕ} (R : Arcs (Fin m)) (ok : Tournament R) :
    wins R = Fin.val ↔ R = orderWins m := by
  exact ScoreLift.rowsForced R ok

theorem blocks {m l p : ℕ} [NeZero p] (R : Arcs (Fin m)) (C : Arcs (Fin l))
    (X : Sheet m l) (D : Fin l → Cyclic p) (hr : Tournament R) (hc : Tournament C) :
    Tournament (build R C X D) ∧ stable (rotate m) (build R C X D) := by
  exact ScoreLift.blocks R C X D hr hc

theorem shape {m l p : ℕ} [NeZero p] (F : Arcs (Players m l p)) (ok : Tournament F)
    (fix : stable (rotate m) F) :
    ∃ (R : Arcs (Fin m)) (C : Arcs (Fin l)) (X : Sheet m l) (D : Fin l → Cyclic p),
      Tournament R ∧ Tournament C ∧ F = build R C X D := by
  exact ScoreLift.shape F ok fix

theorem totals {m l p : ℕ} [NeZero p] (R : Arcs (Fin m)) (C : Arcs (Fin l))
    (X : Sheet m l) (D : Fin l → Cyclic p) (hc : Tournament C) :
    (∀ i, wins (build R C X D) (.inl i) = wins R i + p * rows X i) ∧
    (∀ j a, wins (build R C X D) (.inr (j,a)) = half p + p * wins C j + (m - cols X j)) := by
  exact ScoreLift.totals R C X D hc

theorem scores {m l p : ℕ} [NeZero p] (R : Arcs (Fin m)) (C : Arcs (Fin l))
    (X : Sheet m l) (D : Fin l → Cyclic p) (hr : Tournament R) (hc : Tournament C)
    (r : Fin m → ℕ) (c : Fin l → ℕ) (hp : m < p) (bounds : ∀ j, c j ≤ m) :
    wins (build R C X D) = query p r c ↔
      R = orderWins m ∧ wins C = regular l ∧ rows X = r ∧ cols X = c := by
  exact ScoreLift.scores R C X D hr hc r c hp bounds

theorem factor {m l p : ℕ} [NeZero p] [Fact p.Prime] (r : Fin m → ℕ) (c : Fin l → ℕ)
    (hp : m < p) (odd : Odd p) (bounds : ∀ j, c j ≤ m) :
    Nat.card (Fiber (query p r c)) ≡ Nat.card (Tables r c) *
      Nat.card (Fiber (regular l)) * (2^half p)^l [MOD p] := by
  exact ScoreLift.factor r c hp odd bounds

theorem congruence {m l p k : ℕ} [NeZero p] [NeZero l] [Fact p.Prime]
    (r : Fin m → ℕ) (c : Fin l → ℕ) (hp : m < p) (odd : Odd p)
    (bounds : ∀ j, c j ≤ m) (size : l = p^k) :
    Nat.card (Fiber (query p r c)) ≡ 2^half (p*l) * Nat.card (Tables r c) [MOD p] := by
  exact ScoreLift.congruence r c hp odd bounds size

theorem close {m l p : ℕ} (r : Fin m → ℕ) (c : Fin l → ℕ)
    (hp : m < p) (odd : Odd p) (ol : Odd l)
    (near : ∀ i, r i ≤ half l + p ∧ half l ≤ r i + p) (v : Players m l p) :
    2 * query p r c v + 1 ≤ m + l*p + 4*p^2 ∧
    m + l*p ≤ 2 * query p r c v + 1 + 4*p^2 := by
  exact ScoreLift.close r c hp odd ol near v

theorem recover {m l : ℕ} (r : Fin m → ℕ) (c : Fin l → ℕ)
    (primes : Finset ℕ) (valid : ∀ p ∈ primes, Nat.Prime p ∧ 2 < p)
    (big : 2^(m*l) < ∏ p ∈ primes, p) (e : ℕ → ℕ) (y : ℕ)
    (small : y ≤ 2^(m*l))
    (res : ∀ p ∈ primes, 2^(e p) * y ≡ 2^(e p) * Nat.card (Tables r c) [MOD p]) :
    y = Nat.card (Tables r c) := by
  exact ScoreLift.recover r c primes valid big e y small res

end ScoreLiftChallenge
