module

public import BalancedExchange.Order

public section
open Finset
open BalancedExchange

namespace BalancedExchangeChallenge

variable {V B : Type} [DecidableEq V] [DecidableEq B] {n : ℕ}
  {w : V → V → ℝ} {a : V → ℝ} {L : Finset (Finset V)} {c : Finset V → ℝ}
  {p q : V → B} {i j : B} {d : ℝ} {g : B → B → ℝ}

theorem four_of_rep (sym : ∀ u v, w u v = w v u) (rep : Represents w a L c)
    (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 ≤ c S) : FourPoint w := by
  exact BalancedExchange.four_of_rep sym rep lam pos

theorem flat_triangle (sym : ∀ u v, w u v = w v u) (rep : Represents w (fun _ => d) L c)
    (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 ≤ c S) : StrongTriangle w := by
  exact BalancedExchange.flat_triangle sym rep lam pos

theorem lifted_four (four : FourPoint w) (d : ℝ) : FourPoint (lifted w d) := by
  exact BalancedExchange.lifted_four four d

theorem lifted_strong (strong : StrongTriangle w) (d : ℝ) : StrongTriangle (lifted w d) := by
  exact BalancedExchange.lifted_strong strong d

variable [Fintype V]

theorem metric_lift (sym : ∀ u v, w u v = w v u) : ∃ d, MetricMatrix (lifted w d) := by
  exact BalancedExchange.metric_lift sym

theorem representation (sym : ∀ u v, w u v = w v u) (four : FourPoint w) :
    ∃ (a : V → ℝ) (L : Finset (Finset V)) (c : Finset V → ℝ),
      Hierarchy L ∧ (∀ S ∈ L, 0 ≤ c S) ∧ Represents w a L c := by
  exact BalancedExchange.representation sym four

variable [Fintype B]

theorem lift_invariant (w : V → V → ℝ) (hp : Balanced p n) (hq : Balanced q n) (d : ℝ) :
    cut (lifted w d) p - cut (lifted w d) q = cut w p - cut w q := by
  exact BalancedExchange.lift_invariant w hp hq d

theorem sharp_gap (ne : i ≠ j) (n : ℕ) :
    ∃ (w : (B × Fin n) → (B × Fin n) → ℝ) (p q : (B × Fin n) → B) (g : B → B → ℝ),
      (∀ u v, w u v = w v u) ∧ (∀ u, w u u = 0) ∧ (∀ u v, w u v = 0 ∨ w u v = 1) ∧
      StrongTriangle w ∧ FourPoint w ∧ Balanced p n ∧ Balanced q n ∧ (∀ a b, 0 ≤ g a b) ∧ Bounds w p g ∧
      (∀ u v, g u v = if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then 2 else 0) ∧
      (∑ a, ∑ b, g a b) = 4 ∧ cut w p - cut w q = 2 * (↑(n / 2 : ℕ) : ℝ) ∧
      (∀ r : B × Fin n → B, Balanced r n → cut w q ≤ cut w r) := by
  exact BalancedExchange.sharp_gap ne n

variable [Nonempty B]

theorem gap (h : Represents w a L c) (lam : Hierarchy L)
    (pos : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced p n) (hq : Balanced q n)
    (nn : ∀ i j, 0 ≤ g i j) (bound : Bounds w p g) :
    2 * (cut w p - cut w q) ≤ (↑(n / 2 : ℕ) : ℝ) * ∑ i, ∑ j, g i j := by
  exact BalancedExchange.gap h lam pos hp hq nn bound

theorem stable (h : Represents w a L c) (lam : Hierarchy L)
    (pos : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced p n)
    (local_min : ∀ u v, cut w p ≤ cut w (exchange p u v))
    (q : V → B) (hq : Balanced q n) :
    cut w p ≤ cut w q := by
  exact BalancedExchange.stable h lam pos hp local_min q hq

theorem quartet_bound (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hp : Balanced p n) (hq : Balanced q n)
    (nn : ∀ i j, 0 ≤ g i j) (bound : Bounds w p g) :
    2 * (cut w p - cut w q) ≤ (↑(n / 2 : ℕ) : ℝ) * ∑ i, ∑ j, g i j := by
  exact BalancedExchange.quartet_bound sym four hp hq nn bound

end BalancedExchangeChallenge

namespace BalancedExchangeChallenge

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {w : V → V → ℝ} {z : V → ℝ} {a : V → ℝ} {L : Finset (Finset V)} {c : Finset V → ℝ}
  {p q : V → Option B} {n : ℕ} {u v : V} {g : ℝ} {fee : V → ℝ} {x y : Option V → Option B}

omit [DecidableEq V] in
theorem joined_cut (w : V → V → ℝ) (z : V → ℝ) (p : V → Option B) :
    cut (joined w z) (complete p) = augmented w z p := by
  exact BalancedExchange.joined_cut w z p

omit [DecidableEq V] in
theorem complete_spec (p : V → Option B) (n : ℕ) :
    Balanced (complete p) n ↔ Reserved p n := by
  exact BalancedExchange.complete_spec p n

variable [Fintype B]

theorem distinguished_difference (rep : Represents w a L c)
    (hp : Reserved p n) (hq : Reserved q n) (z : V → ℝ) :
    augmented w z p - augmented w z q =
      objective L c (fun v => 2 * (a v - z v)) p - objective L c (fun v => 2 * (a v - z v)) q := by
  exact BalancedExchange.distinguished_difference rep hp hq z

theorem equity (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 < c S) (hp : Reserved p n)
    (bound : ∀ u v, p u ≠ none → p v ≠ none →
      objective L c fee p ≤ objective L c fee (exchange p u v)) :
    ∀ S ∈ L, Equitable p S := by
  exact BalancedExchange.equity lam pos hp bound

variable [Nonempty B]

theorem realize_uniform (lam : Hierarchy L) (hp : Uniform p n)
    (even : ∀ S ∈ L, Equitable p S) (hu : p u = none) (hv : p v ≠ none) :
    ∃ r, Uniform r n ∧ Trade p r u v ∧ (∀ S ∈ L, Equitable r S) ∧ edits p r ≤ n + 1 := by
  exact BalancedExchange.realize_uniform lam hp even hu hv

theorem realize (lam : Hierarchy L) (hp : Reserved p n)
    (even : ∀ S ∈ L, Equitable p S) (hu : p u = none) (hv : p v ≠ none) :
    ∃ r, Reserved r n ∧ Trade p r u v ∧ (∀ S ∈ L, Equitable r S) ∧ edits p r ≤ n + 1 := by
  exact BalancedExchange.realize lam hp even hu hv

theorem trade_gap (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 ≤ c S)
    (hp : Reserved p n) (hq : Reserved q n) (old : ∀ S ∈ L, Equitable p S)
    (bound : ∀ u v r, p u = none → p v ≠ none → Reserved r n → Trade p r u v →
      (∀ S ∈ L, Equitable r S) → edits p r ≤ n + 1 →
      objective L c fee p - objective L c fee r ≤ g) :
    objective L c fee p - objective L c fee q ≤
      (↑(#(block p none \ block q none)) : ℝ) * g := by
  exact BalancedExchange.trade_gap lam pos hp hq old bound

theorem augmented_gap (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hp : Reserved p n) (hq : Reserved q n)
    (stable : ∀ u v, p u ≠ none → p v ≠ none →
      augmented w z p ≤ augmented w z (exchange p u v))
    (bound : ∀ u v r, p u = none → p v ≠ none → Reserved r n → Trade p r u v →
      edits p r ≤ n + 1 → augmented w z p - augmented w z r ≤ g) :
    augmented w z p - augmented w z q ≤
      (↑(#(block p none \ block q none)) : ℝ) * g := by
  exact BalancedExchange.augmented_gap sym four hp hq stable bound

theorem radius (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hp : Reserved p n) (hq : Reserved q n)
    (stable : ∀ u v, p u ≠ none → p v ≠ none →
      augmented w z p ≤ augmented w z (exchange p u v))
    (better : augmented w z q < augmented w z p) :
    ∃ u v r, p u = none ∧ p v ≠ none ∧ Reserved r n ∧ Trade p r u v ∧
      edits p r ≤ n + 1 ∧ augmented w z r < augmented w z p := by
  exact BalancedExchange.radius sym four hp hq stable better

theorem pair_radius (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hx : Balanced x n) (pair : Pairwise (joined w z) x n)
    (hy : Balanced y n) (better : cut (joined w z) y < cut (joined w z) x) :
    ∃ r : Option V → Option B, Balanced r n ∧ cut (joined w z) r < cut (joined w z) x ∧
      edits x r ≤ n+1 ∧ 3 ≤ changed x r ∧ changed x r ≤ min (Fintype.card B + 1) (n+1) := by
  exact BalancedExchange.pair_radius sym four hx pair hy better

theorem sharp_radius {m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ (w : Lane n (Fin m) → Lane n (Fin m) → ℝ) (z : Lane n (Fin m) → ℝ)
      (x y : Option (Lane n (Fin m)) → Option (Fin m)),
      (∀ u v, w u v = w v u) ∧ (∀ u, w u u = 0) ∧ (∀ u v, 0 ≤ w u v) ∧
      (∀ u, 0 ≤ z u) ∧ StrongTriangle w ∧ FourPoint w ∧ Balanced x n ∧ Pairwise (joined w z) x n ∧
      Balanced y n ∧ cut (joined w z) y < cut (joined w z) x ∧
      edits x y = n+1 ∧ changed x y = min (m+1) (n+1) ∧
      ∀ r : Option (Lane n (Fin m)) → Option (Fin m), Balanced r n →
        cut (joined w z) r < cut (joined w z) x →
        cut (joined w z) x - cut (joined w z) r = 1 ∧
        n+1 ≤ edits x r ∧ min (m+1) (n+1) ≤ changed x r := by
  exact BalancedExchange.sharp_radius hn hm

end BalancedExchangeChallenge

namespace BalancedExchangeChallenge

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Fintype E]
  {p q : V → B} {L : Finset (Finset V)} {c : Finset V → ℝ} {h : V → B → ℝ}
  {π : B → ℝ} {τ : Finset V → B → ℝ}
  {r : E → B} {n : ℕ} {w : V → V → ℝ} {a : V → ℝ}
  {x : V ⊕ E → B} {R : Finset (E → B)}

theorem certificate_sound (nn : ∀ S ∈ L, 0 ≤ c S) (cert : Certificate L c h p π τ)
    (same : Quotas p q) : loadCost L c h p ≤ loadCost L c h q := by
  exact BalancedExchange.certificate_sound nn cert same

theorem alternative (lam : Hierarchy L) (nn : ∀ S ∈ L, 0 ≤ c S) (h : V → B → ℝ) (p : V → B) :
    (∃ π τ, Certificate L c h p π τ) ∨
    ∃ q, Quotas p q ∧ (∀ S ∈ L, ∀ i, |countAt q S i - countAt p S i| ≤ 1) ∧
      loadCost L c h q < loadCost L c h p := by
  exact BalancedExchange.alternative lam nn h p

theorem certificate_iff (lam : Hierarchy L) (nn : ∀ S ∈ L, 0 ≤ c S) :
    (∃ π τ, Certificate L c h p π τ) ↔ ∀ q, Quotas p q → loadCost L c h p ≤ loadCost L c h q := by
  exact BalancedExchange.certificate_iff lam nn

theorem phase (L : Finset (Finset V)) (b : Finset V → ℕ) (d : V → B → ℕ)
    (m : ℕ) (path : ℕ → V → B)
    (best : ∀ q, Quotas (path 0) q → truncatedCost L b d (path 0) ≤ truncatedCost L b d q)
    (decrease : ∀ t < m, Quotas (path t) (path (t+1)) ∧
      bitsCost L b d (path (t+1)) < bitsCost L b d (path t)) :
    m ≤ Fintype.card V + #L * (Fintype.card V)^2 := by
  exact BalancedExchange.phase L b d m path best decrease

theorem residual_difference (rep : Represents w a L c) (hp : Balanced (Sum.elim p r) n)
    (hq : Balanced (Sum.elim q r) n) (z : V → E → ℝ) (k : E → E → ℝ) :
    cut (combined w z k) (Sum.elim p r) - cut (combined w z k) (Sum.elim q r) =
      loadCost L c (residualFee a z r n) p - loadCost L c (residualFee a z r n) q := by
  exact BalancedExchange.residual_difference rep hp hq z k

theorem grouped_price (rep : Represents w a L c) (lam : Hierarchy L)
    (nn : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced (Sum.elim p r) n) (z : V → E → ℝ) (k : E → E → ℝ) :
    (∃ π τ, Certificate L c (residualFee a z r n) p π τ) ↔
      ∀ q, Balanced (Sum.elim q r) n →
        cut (combined w z k) (Sum.elim p r) ≤ cut (combined w z k) (Sum.elim q r) := by
  exact BalancedExchange.grouped_price rep lam nn hp z k

theorem global_certificate (rep : Represents w a L c) (lam : Hierarchy L)
    (nn : ∀ S ∈ L, 0 ≤ c S) (hx : Balanced x n) (cover : Covers R n)
    (z : V → E → ℝ) (k : E → E → ℝ) :
    (∀ y : V ⊕ E → B, Balanced y n → cut (combined w z k) x ≤ cut (combined w z k) y) ↔
      ∀ r ∈ R, (∀ i, #(block r i) ≤ n) → ∃ p π τ, Balanced (Sum.elim p r) n ∧
        Certificate L c (residualFee a z r n) p π τ ∧
        cut (combined w z k) x ≤ cut (combined w z k) (Sum.elim p r) := by
  exact BalancedExchange.global_certificate rep lam nn hx cover z k

variable [DecidableEq E] {y : V ⊕ E → B} {z : V → E → ℝ} {k : E → E → ℝ}

theorem proximity (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hx : Balanced x n) (hy : Balanced y n)
    (stable : ∀ u v, (∀ e, x (.inl u) ≠ x (.inr e)) → (∀ e, x (.inl v) ≠ x (.inr e)) →
      cut (combined w z k) x ≤ cut (combined w z k) (exchange x (.inl u) (.inl v))) :
    ∃ t, Balanced t n ∧ cut (combined w z k) t ≤ cut (combined w z k) y ∧
      edits x t ≤ Fintype.card E * n^2 := by
  exact BalancedExchange.proximity sym four hx hy stable

end BalancedExchangeChallenge

namespace BalancedExchangeChallenge

variable {k n d : ℕ}

theorem sharp_order (hk : 3 ≤ k) (hn : 2 ≤ n) (hd : 2 ≤ d) : FarExample k n d := by
  exact BalancedExchange.sharp_order hk hn hd

end BalancedExchangeChallenge
