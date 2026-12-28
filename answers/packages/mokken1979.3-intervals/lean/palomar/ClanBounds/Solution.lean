module

public import ClanBounds.Lower

public section
open Finset
open ClanBounds
open scoped Classical

namespace ClanBoundsChallenge

theorem tight {V : Type} {G : SimpleGraph V} {S : Set V} {m n : ℕ}
    (h : Clan G S m n) (b : Boundary G S) :
    ¬ Ambient G S (n-1) ∧ ¬ Inside G S (m-1) := by
  exact ClanBounds.tight h b

theorem closed {V : Type} {G : SimpleGraph V} {S : Set V} {m n : ℕ}
    (hn : 0 < n) (hm : n ≤ m) (hs : S.Nonempty) (hb : ¬ Boundary G S) :
    Clan G S m n ↔ Inside G S n := by
  exact ClanBounds.closed hn hm hs hb

theorem ceiling {V : Type} {G : SimpleGraph V} {S : Set V} {m n : ℕ}
    (h : Clan G S m n) (b : Boundary G S) (hgap : n < m) :
    m + 2 ≤ 2*n := by
  exact ClanBounds.ceiling h b hgap

theorem antipode {m : ℕ} (a b c d : Word m) :
    ∃ w : Word m, hammingDist w a = m ∧ hammingDist w b = m ∧
      hammingDist w c = m ∧ hammingDist w d = m := by
  exact ClanBounds.antipode a b c d

theorem ground {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
    Inside (host m n) (Base m n) m ∧ Ambient (host m n) (Base m n) n ∧
      ∀ U, Base m n ⊆ U → Ambient (host m n) U n → U ⊆ Base m n := by
  exact ClanBounds.ground hn hm

theorem middle {m n : ℕ} {U : Set (Label m n)} {p q : Pair m}
    (hn : 2 ≤ n) (hu : m + 2 ≤ 2*n) (hi : Inside (host m n) U m)
    (hp : Full U p) (hq : Full U q) :
    min (gap p q.1) (gap p q.2) < n := by
  exact ClanBounds.middle hn hu hi hp hq

theorem barrier {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) (hu : m + 2 ≤ 2*n)
    (U : Set (Label m n)) (hs : Base m n ⊆ U) (hi : Inside (host m n) U m) :
    U ⊆ Base m n := by
  exact ClanBounds.barrier hn hm hu U hs hi

theorem construction {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) (hu : m + 2 ≤ 2*n) :
    Clan (host m n) (Base m n) m n ∧ Boundary (host m n) (Base m n) := by
  exact ClanBounds.construction hn hm hu

theorem spectrum (m n : ℕ) :
    Feasible m n ↔ 0 < n ∧ n ≤ m ∧ (m = n ∨ m + 2 ≤ 2*n) := by
  exact ClanBounds.spectrum m n

end ClanBoundsChallenge
