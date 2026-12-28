module

public import RamanujanQuotients.Main

public section
open Finset
open scoped Classical
open RamanujanQuotients

namespace RamanujanQuotientsChallenge

theorem pair {G I : Type} [Group G] (D : Fold G I) :
    (∀ x, decode D (project D x) (D.side x) = x) ∧
    (∀ x b, project D (decode D x b) = x ∧ D.side (decode D x b) = b) := by
  exact RamanujanQuotients.pair D

theorem edge {G I : Type} [Group G] (D : Fold G I) (x : Part D) (i : I) :
    (step D x i).1 = D.h * (x.1 * D.s i) ∧
    ∀ b, decode D x b * D.s i = decode D (step D x i) (!b) := by
  exact RamanujanQuotients.edge D x i

theorem simple {G I : Type} [Group G] (D : Fold G I)
    (hd : Function.Injective D.s)
    (ht : ∀ x i, x * D.s i ≠ D.h * x)
    (rev : I → I) (hr : ∀ i, D.s i * D.s (rev i) = 1) (x : Part D) :
    Function.Injective (step D x) ∧ (∀ i, step D x i ≠ x) ∧
    ∀ i, step D (step D x i) (rev i) = x := by
  exact RamanujanQuotients.simple D hd ht rev hr x

theorem endpoint {G I : Type} [Group G] (D : Fold G I) (x : G) (w : List I) :
    walk D (project D x) w = project D (x * value D w) := by
  exact RamanujanQuotients.endpoint D x w

theorem connected {G I : Type} [Group G] (D : Fold G I) (hc : spans D) :
    (∀ x y : Part D, ∃ w : List I, walk D x w = y) ∧
    ¬ ∃ f : Part D → Bool, ∀ x i, f (step D x i) = !(f x) := by
  exact RamanujanQuotients.connected D hc

theorem sheet {G I : Type} [Group G] [Fintype G] (D : Fold G I) :
    Fintype.card G = 2 * Fintype.card (Part D) ∧
    ∀ (b : Bool) (f : Part D → ℝ),
      (∑ x : G, if D.side x = b then f (project D x) else 0) = ∑ x, f x := by
  exact RamanujanQuotients.sheet D

theorem transfer {G I : Type} [Group G] [Fintype G] [Fintype I]
    (D : Fold G I) (R : ℝ) (hb : relative D R)
    (f : Part D → ℝ) (z : ℝ) (hf : f ≠ 0) (hz : ∑ x, f x = 0)
    (he : mode (step D) f z) : |z| ≤ R := by
  exact RamanujanQuotients.transfer D R hb f z hf hz he

theorem closure {G I : Type} [Group G] (D : Fold G I) (w : List I)
    (ho : ∀ x, D.side (x * value D w) = !(D.side x)) (x : G) :
    walk D (project D x) w = project D x ↔ x * value D w = D.h * x := by
  exact RamanujanQuotients.closure D w ho x

theorem fixedCount {G I : Type} [Group G] [Fintype G] (D : Fold G I) (w : List I)
    (ho : ∀ x, D.side (x * value D w) = !(D.side x))
    (x : G) (hx : x * value D w = D.h * x) :
    2 * Fintype.card (roots D w) = Fintype.card (commuting D) := by
  exact RamanujanQuotients.fixedCount D w ho x hx

theorem traceZero {K : Type} [Field K] (a b c d : K)
    (hn : ¬ (a = d ∧ b = 0 ∧ c = 0)) :
    (a^2 + b*c = c*b + d^2 ∧ a*b + b*d = 0 ∧ c*a + d*c = 0) ↔ a+d = 0 := by
  exact RamanujanQuotients.traceZero a b c d hn

theorem candidate (P Q : ℕ) (hp : P % 4 = 1) (hq : Q % 8 = 1)
    (hl : 9*Q < P) :
    ∃ r m : ℕ, (r = 1 ∨ r = 3) ∧ 0 < m ∧ P = r^2 * Q + 4*m ∧ suitable m := by
  exact RamanujanQuotients.candidate P Q hp hq hl

theorem admissible (m : ℕ) (hm : suitable m) :
    ∀ a b : ℕ, m ≠ 4^a * (8*b+7) := by
  exact RamanujanQuotients.admissible m hm

theorem witness (P q p : ℕ) (hp : P % 4 = 1) (hq : q^2 % 8 = 1)
    (hl : 9*q^2 < P) (hprime : Nat.Prime p) (hlarge : 5 ≤ p) (hne : ¬p ∣ q)
    (hleg : ∀ m : ℕ, 0 < m → (∀ a b : ℕ, m ≠ 4^a * (8*b+7)) →
      ∃ x y z : ℕ, m = x^2 + y^2 + z^2) :
    ∃ r x y z : ℕ, (r = 1 ∨ r = 3) ∧ ¬p ∣ r*q ∧
      P = (r*q)^2 + (2*x)^2 + (2*y)^2 + (2*z)^2 := by
  exact RamanujanQuotients.witness P q p hp hq hl hprime hlarge hne hleg

end RamanujanQuotientsChallenge
