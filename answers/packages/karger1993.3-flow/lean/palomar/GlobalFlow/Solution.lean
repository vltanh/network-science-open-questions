module

public import GlobalFlow.Finish

public section
open Finset
open GlobalFlow
open scoped Classical

namespace GlobalFlowChallenge

variable {V : Type}

theorem bound (m n q k D : ℤ) (hm : 1 ≤ m) (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hs : 16 * m^2 * (n+4) * (2*m+1) * q ≤ k) (hd : 0 < D) (hb : D ≤ m*q) :
    8 * (2*m * ((n+4) * ((2*m+1)*D))) ≤ k ∧
    n * ((2*m+1)*D) + 4*m*D + 2*D < (n+4) * ((2*m+1)*D) := by
  exact GlobalFlow.bound m n q k D hm hn hq hs hd hb

theorem width [Fintype V] (R : V → V → Prop)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (anti : ∀ x y, R x y → R y x → x = y)
    (d : V → V → ℤ) (pos : ∀ x y, 0 ≤ d x y) (zero : ∀ x, d x x = 0)
    (k : ℤ) (hk : 0 < k) (small : 8 * thin R d ≤ k)
    (deg : ∀ x, 2*k ≤ (∑ y, d x y) + ∑ y, d y x)
    (net : ∀ S, cut (rev d) S - cut d S ≤ 2*k)
    (A : Finset V) (free : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬R x y) :
    A.card ≤ 2 := by
  exact GlobalFlow.width R trans anti d pos zero k hk small deg net A free

theorem clipped [Fintype V] (R : V → V → Prop) (d : V → V → ℤ)
    (pos : ∀ x y, 0 ≤ d x y) (b : V → ℤ) (D m : ℤ) (hd : 0 ≤ D)
    (balance : (∑ x, b x) = 0) (lo : ∀ X : Finset V, -D ≤ ∑ x ∈ X, b x)
    (hi : ∀ X : Finset V, (∑ x ∈ X, b x) ≤ D)
    (fit : ∀ X, (∑ x ∈ X, b x) ≤ cut d X)
    (mass : (∑ x, ∑ y, min D (d x y)) ≤ 2*m*D) :
    good R (fun x y => min D (d x y)) b univ ((2*m+1)*D) := by
  exact GlobalFlow.clipped R d pos b D m hd balance lo hi fit mass

theorem split (R : V → V → Prop) (c : V → V → ℤ) (b : V → ℤ)
    (U A : Finset V) (u v : V) (M : ℤ)
    (ok : good R c b U M) (opt : pivot R c b U A u v) :
    good R c (left c b (U \ A) u (slack c b U A)) A M ∧
    good R c (right c b A v (slack c b U A)) (U \ A) M := by
  exact GlobalFlow.split R c b U A u v M ok opt

theorem combine (R : V → V → Prop) (c : V → V → ℤ) (b : V → ℤ)
    (U A : Finset V) (u v : V) (M : ℤ) (f g : V → V → ℤ)
    (pos : ∀ x y, 0 ≤ c x y) (ok : good R c b U M) (opt : pivot R c b U A u v)
    (lf : routes R c (left c b (U \ A) u (slack c b U A)) A M f)
    (rg : routes R c (right c b A v (slack c b U A)) (U \ A) M g) :
    routes R c b U M (splice c f g A u v (slack c b U A)) := by
  exact GlobalFlow.combine R c b U A u v M f g pos ok opt lf rg

theorem construct (R : V → V → Prop)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (anti : ∀ x y, R x y → R y x → x = y)
    (c : V → V → ℤ) (pos : ∀ x y, 0 ≤ c x y)
    (wide : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬R x y) → A.card ≤ 2)
    (U : Finset V) (b : V → ℤ) (M : ℤ) (ok : good R c b U M) :
    ∃ f, routes R c b U M f := by
  exact GlobalFlow.construct R trans anti c pos wide U b M ok

end GlobalFlowChallenge
