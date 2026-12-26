module

public import IsomerDelay.Schreier

public section

open Finset IsomerDelay

namespace IsomerDelayChallenge

theorem completion {V : Type*} [Fintype V] [DecidableEq V]
    (P : Graph V) (r : V → ℕ) (conn : Prop) :
    (∃ F, Valid F ∧ degree F = r ∧ (conn → Connected (P+F))) ↔
      ∃ m, ∑ i, r i = 2*m ∧ (∀ i, r i ≤ m) ∧
        (conn → (cuts P).card ≤ 2^m * 2 ∧
          ∀ s, Closed P s → ∀ i j, s i ≠ s j → ∃ c, s c ≠ s i ∧ 0 < r c) := by
  exact IsomerDelay.completion P r conn

theorem box {I : Type*} {s : Finset I} {h : ℕ} {lo hi : I → ℕ}
    (bounds : ∀ i ∈ s, lo i ≤ hi i) :
    (∃ f : I → ℕ, (∀ i ∈ s, lo i ≤ f i ∧ f i ≤ hi i) ∧ ∑ i ∈ s, f i = h) ↔
    ∑ i ∈ s, lo i ≤ h ∧ h ≤ ∑ i ∈ s, hi i := by
  exact IsomerDelay.box bounds

theorem row_test {I : Type*} [DecidableEq I] {t O : Finset I} {U R : I → ℕ}
    {h L H M b m : ℕ}
    (box0 : L ≤ H) (mass0 : H ≤ M)
    (pos : ∀ i ∈ O, 1 ≤ U i) (cap : ∀ i ∈ O, U i ≤ R i)
    (sub : t ⊆ O) (size : t.card = min O.card (h-L))
    (top : ∀ i ∈ O \ t, ∀ j ∈ t, U i < U j ∨ U i = U j ∧ R i ≤ R j) :
    (∃ s ⊆ O, b + O.card ≤ m + s.card ∧
      (b + O.card ≤ s.card ∨ h < M + ∑ i ∈ s, R i) ∧
      ∃ x, L ≤ x ∧ x ≤ H ∧ ∃ f : I → ℕ,
        (∀ i ∈ s, 1 ≤ f i ∧ f i ≤ U i) ∧ x + ∑ i ∈ s, f i = h) ↔
    L + t.card ≤ h ∧ h ≤ H + ∑ i ∈ t, U i ∧ b + O.card ≤ m + t.card ∧
      (b + O.card ≤ t.card ∨ h < M + ∑ i ∈ t, R i) := by
  exact IsomerDelay.row_test box0 mass0 pos cap sub size top

theorem merge {V : Type*} [Fintype V] [DecidableEq V] {X F Y : Graph V}
    (v : Valid F) (w : Valid Y) (deg : degree F = degree Y)
    (goal : Connected (X+Y)) (bad : ¬ Connected (X+F)) :
    ∃ T, Valid T ∧ degree T = degree F ∧
      (cuts (X+F)).card = 2 * (cuts (X+T)).card ∧ Small (X+F) (X+T) 4 := by
  exact IsomerDelay.merge v w deg goal bad

theorem repair {V : Type*} [Fintype V] [DecidableEq V] {X F Y : Graph V}
    {k : ℕ} (v : Valid F) (w : Valid Y) (deg : degree F = degree Y)
    (goal : Connected (X+Y))
    (bound : (cuts (X+F)).card ≤ 2^k * (cuts (X+Y)).card) :
    ∃ T, Valid T ∧ degree T = degree F ∧ Connected (X+T) ∧ Small (X+F) (X+T) (4*k) := by
  exact IsomerDelay.repair v w deg goal bound

theorem decrease {V : Type*} [Fintype V] [DecidableEq V] {X : Graph V} {a b : V} {t : ℕ}
    (v : Valid X) (ne : a ≠ b) (ht : 0 < t) {u : ℕ} (hu : 0 < u)
    (pa : u ≤ degree X a) (pb : u ≤ degree X b)
    (off : ∀ z, a ≠ z → b ≠ z → 2 * degree X z + u ≤ mass X)
    (lim : t = 1 ∨ Fintype.card V ^ 2 * t ≤ u) :
    ∃ R S, Valid R ∧ Valid S ∧ mass R ≤ 6 ∧ mass S ≤ 4 ∧
      t • R ≤ X ∧ degree R = degree (S + edge a b) := by
  exact IsomerDelay.decrease v ne ht hu pa pb off lim

theorem advance {V : Type*} [Fintype V] [DecidableEq V] {X Y : Graph V} {conn : Prop} {L : Graph V} {r : V → ℕ}
    (x : Fibre L r conn X) (y : Fibre L r conn Y) (ne : X ≠ Y) :
    ∃ Z t, Fibre L r conn Z ∧ Packet X Z ∧ X ⊓ Y ≤ Z ∧
      gap Y Z + t ≤ gap Y X ∧ gap Y X ≤ (2 * Fintype.card V ^ 4) * t := by
  exact IsomerDelay.advance x y ne

theorem binary_diameter {V : Type*} [Fintype V] [DecidableEq V] {X Y : Graph V} {conn : Prop} {L : Graph V} {r : V → ℕ}
    (x : Fibre L r conn X) (y : Fibre L r conn Y) :
    Walk (Fibre L r conn) ((2 * Fintype.card V ^ 4) * (Nat.log 2 (gap Y X) + 1)) X Y := by
  exact IsomerDelay.binary_diameter x y

theorem packet_exponent {V : Type*} {X R : Graph V}
    [Fintype V] {k : ℕ} (live : 0 < mass R)
    (h : (2^k : ℕ) • R ≤ X) : k ≤ Nat.log 2 (mass X) := by
  exact IsomerDelay.packet_exponent live h

theorem layer {V : Type*} [Fintype V] [DecidableEq V] {X Y : Graph V} {a b : V} {conn : Prop} {P : Graph V}
    (v : Valid X) (w : Valid Y) (ne : a ≠ b)
    {t u : ℕ} (ht : 0 < t) (hu : 0 < u)
    (pa : u ≤ degree X a) (pb : u ≤ degree X b)
    (off : ∀ z, a ≠ z → b ≠ z → 2 * degree X z + u ≤ mass X)
    (lim : t = 1 ∨ Fintype.card V ^ 2 * t ≤ u)
    (eq : degree X = degree (Y + t • edge a b))
    (src : conn → Connected (P+X)) (goal : conn → Connected (P+Y)) :
    ∃ R S G T, Valid R ∧ Valid S ∧ Valid G ∧ Valid T ∧
      mass R ≤ 6 ∧ mass S ≤ 4 ∧ t • R ≤ X ∧ G + t • R = X + t • S ∧
      Small G T 12 ∧ degree T = degree Y ∧ (conn → Connected (P+T)) := by
  exact IsomerDelay.layer v w ne ht hu pa pb off lim eq src goal

theorem pair_orbit {G X H D : Type*} [Group G] [MulAction G X] [MulAction G H] [MulAction G D]
    (A : Atlas G X H D) {h h' : H} {d d' : D}
    : A.key h d = A.key h' d' ↔
    ∃ g : G, g • h = h' ∧ g • d = d' := by
  exact IsomerDelay.pair_orbit A

theorem key_set {G X H D : Type*} [Group G] [MulAction G X] [MulAction G H] [MulAction G D]
    (A : Atlas G X H D)
    (g : G) (u : X) : A.keys (g • u) = A.keys u := by
  exact IsomerDelay.key_set A g u

theorem recover {G X H D : Type*} [Group G] [MulAction G X] [MulAction G H] [MulAction G D]
    (A : Atlas G X H D) {h h' : H} {d d' : D}
    (eq : A.key h d = A.key h' d') :
    A.aligned h d h' d' • A.lift h d = A.lift h' d' := by
  exact IsomerDelay.recover A eq

theorem same_parent {G X H D : Type*} [Group G] [MulAction G X] [MulAction G H] [MulAction G D]
    (A : Atlas G X H D) {x y : X}
    (nonempty : (A.keys x).Nonempty) :
    (∃ g : G, g • x = y) ↔ ∃ p, p ∈ A.keys x ∧ p ∈ A.keys y := by
  exact IsomerDelay.same_parent A nonempty

theorem lifts {G X H D : Type*} [Group G] [MulAction G X] [MulAction G H] [MulAction G D]
    (A : Atlas G X H D) {h : H} {d : D}
    {s : G} (first : s • (A.key h d).1 = (A.key h d).1)
    (second : s • (A.key h d).2 = (A.key h d).2) :
    ((A.transport h d)⁻¹ * s * A.transport h d) • A.lift h d = A.lift h d := by
  exact IsomerDelay.lifts A first second

theorem automorphisms {G X H D : Type*} [Group G] [MulAction G X] [MulAction G H] [MulAction G D]
    (A : Atlas G X H D) {h : H} {d : D}
    (K : Subgroup G) (ok : A.allowed h d)
    (ties : ∀ u e, A.allowed u e → A.lift u e = A.lift h d → A.key u e = A.key h d →
      A.aligned h d u e ∈ K)
    (fix : ∀ s : G, s • (A.key h d).1 = (A.key h d).1 → s • (A.key h d).2 = (A.key h d).2 →
      (A.transport h d)⁻¹ * s * A.transport h d ∈ K)
    (g : G) (hg : g • A.lift h d = A.lift h d) : g ∈ K := by
  exact IsomerDelay.automorphisms A K ok ties fix g hg

theorem orbit_loops {G D : Type*} [Group G] [MulAction G D]
    (S : Set G) (x : D) (p : D → G)
    (root : p x = 1)
    (rep : ∀ h ∈ Subgroup.closure S, p (h • x) ∈ Subgroup.closure S ∧ p (h • x) • x = h • x)
    (u : G) :
    (u ∈ Subgroup.closure S ∧ u • x = x) ↔
    u ∈ Subgroup.closure {g : G | ∃ a ∈ S, ∃ h ∈ Subgroup.closure S,
      g = (p ((a*h) • x))⁻¹ * a * p (h • x)} := by
  exact IsomerDelay.orbit_loops S x p root rep u

theorem lift_marked {V : Type*} [DecidableEq V] {X Y : Graph V}
    {C : Type*} (colour : V → C) (P : Graph V)
    (D I : Finset V) (p : Equiv.Perm V)
    (colour_ok : ∀ x, colour (p x) = colour x)
    (iso : ∀ x y, Y (p x) (p y) = X x y)
    (carry : ∀ x, p x ∈ D ↔ x ∈ D)
    (marked : ∀ x ∈ I, p x = x)
    (inactive : ∀ x y, x ∈ D ∨ y ∈ D → Y x y = 0)
    (support : ∀ x y, 0 < P x y → x ∈ D ∪ I ∧ y ∈ D ∪ I) :
    ∃ q : Equiv.Perm V, (∀ x, colour (q x) = colour x) ∧
      (∀ x ∈ D ∪ I, q x = x) ∧ ∀ x y, (P+Y) (q x) (q y) = (P+X) x y := by
  exact IsomerDelay.lift_marked colour P D I p colour_ok iso carry marked inactive support

theorem table_size {A B I : Type*} [Fintype I]
    (table : Finset A) (seen : Finset B) (lift : A → B) (place : A → I)
    (mem : ∀ x ∈ table, lift x ∈ seen)
    (unique : ∀ x ∈ table, ∀ y ∈ table, lift x = lift y → place x = place y → x = y) :
    table.card ≤ Fintype.card I * seen.card := by
  exact IsomerDelay.table_size table seen lift place mem unique

theorem prefix_work {I : Type*} (paid : Finset I) (work rows : I → ℕ)
    (B A q T : ℕ) (budget : T ≤ B + ∑ i ∈ paid, work i)
    (rate : ∀ i ∈ paid, work i ≤ B * rows i)
    (count : ∀ i ∈ paid, rows i ≤ A * q) :
    T ≤ (B + paid.card * B * A) * (q+1) := by
  exact IsomerDelay.prefix_work paid work rows B A q T budget rate count

theorem fifo (p T : ℕ) (q : ℕ → ℕ) (pos : 0 < p)
    (budget : ∀ t ≤ T, t ≤ p * (q t + 1)) :
    (∀ j, 1 ≤ j → j ≤ q T → j ≤ q (min (2 * p * j) T)) ∧
      T ≤ 2 * p * (q T + 1) := by
  exact IsomerDelay.fifo p T q pos budget

end IsomerDelayChallenge
