module

public import BalancedNets.Extremes

public section

open BalancedNets

namespace BalancedNetsChallenge

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mass_sum (p : Draw V) (d : V → ℕ) : ∑ g, mass p d g = 1 := by
  exact BalancedNets.mass_sum p d

theorem uniform_full (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (uniform V).Full := by
  exact BalancedNets.uniform_full V

theorem uniform_cap [Nonempty V] (U : Finset V) :
    cap (uniform V) U = (U.card : ℝ) / Fintype.card V := by
  exact BalancedNets.uniform_cap U

theorem fraction_eq (p : Draw V) (S : Finset V) (t : ℕ) (d : V → ℕ) :
    fraction p S t d =
      (∑ σ, ∑ g, mass p (assign σ d) g * (reached g S t).card) /
        ((Fintype.card (Equiv.Perm V) : ℝ) * Fintype.card V) := by
  exact BalancedNets.fraction_eq p S t d

omit [DecidableEq V] in
theorem reach_final (g : Net V) (S T : Finset V) (t : ℕ) :
    Hit g S T t → Hit g S T (Fintype.card V - 1) := by
  exact BalancedNets.reach_final g S T t

theorem frontier_law (p : Draw V) (d : V → ℕ) (S : Finset V) (R : ℕ → Finset V) (n : ℕ) (J : Finset V) :
    (∑ g, mass p d g * bit (Observed g S R n ∧ reached g S (n + 1) \ reached g S n = J)) =
      (∑ g, mass p d g * bit (Observed g S R n)) *
        ∑ K ∈ J.powerset, (-1 : ℝ) ^ K.card *
          cap p (R n ∪ (J \ K)) ^ (∑ x ∈ frontier R n, d x) := by
  exact BalancedNets.frontier_law p d S R n J

theorem uniform_transition [Nonempty V] (d : V → ℕ) (S : Finset V) (R : ℕ → Finset V) (n k : ℕ) :
    (∑ g, mass (uniform V) d g *
      bit (Observed g S R n ∧ (reached g S (n + 1)).card = (R n).card + k)) =
      (∑ g, mass (uniform V) d g * bit (Observed g S R n)) *
        ((Fintype.card V - (R n).card).choose k : ℝ) *
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ((-1 : ℝ) ^ i * ((((R n).card + (k - i) : ℕ) : ℝ) / Fintype.card V) ^
            (∑ x ∈ frontier R n, d x)) := by
  exact BalancedNets.uniform_transition d S R n k

theorem constant_fraction [Nonempty V] (r : ℕ) (S : Finset V) (n : ℕ) :
    fraction (uniform V) S n (fun _ => r) =
      (∑ k ∈ Finset.range (Fintype.card V + 1), (k : ℝ) *
        ∑ g, mass (uniform V) (fun _ => r) g * bit ((reached g S n).card = k)) /
      Fintype.card V := by
  exact BalancedNets.constant_fraction r S n

theorem hit_transfer (p : Draw V) (S T : Finset V) (t : ℕ)
    (d : V → ℕ) (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b ≤ a) :
    chance p S T t (put d i j (a + 1) b) ≤
      chance p S T t (put d i j a (b + 1)) := by
  exact BalancedNets.hit_transfer p S T t d i j hij a b hab

theorem transfer_bound (p : Draw V) (S T : Finset V) (hst : Disjoint S T) (t : ℕ) (htime : 0 < t)
    (d : V → ℕ) (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b ≤ a) :
    let q := cap p Tᶜ
    let m := ∑ x, put d i j 0 0 x
    (S.card : ℝ) * T.card * q ^ (m + b) * (1 - q) * (1 - q ^ (a - b)) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (chance p S T t (put d i j a (b + 1)) - chance p S T t (put d i j (a + 1) b)) := by
  exact BalancedNets.transfer_bound p S T hst t htime d i j hij a b hab

theorem hit_transfer_strict (p : Draw V) (S T : Finset V) (hs : S.Nonempty) (ht : T.Nonempty)
    (hst : Disjoint S T) (hq : 0 < cap p Tᶜ) (hq' : cap p Tᶜ < 1)
    (t : ℕ) (htime : 0 < t) (d : V → ℕ) (i j : V)
    (hij : i ≠ j) (a b : ℕ) (hab : b < a) :
    chance p S T t (put d i j (a + 1) b) <
      chance p S T t (put d i j a (b + 1)) := by
  exact BalancedNets.hit_transfer_strict p S T hs ht hst hq hq' t htime d i j hij a b hab

theorem exterior_chance (p : Draw V) (z : V) (t : ℕ) (ht : 0 < t) (d : V → ℕ) :
    (Fintype.card V : ℝ) * (1 - chance p {z}ᶜ {z} t d) =
      ∑ i, cap p {z}ᶜ ^ ((∑ x, d x) - d i) := by
  exact BalancedNets.exterior_chance p z t ht d

theorem transfer_exact (p : Draw V) (z : V) (t : ℕ) (ht : 0 < t) (d : V → ℕ)
    (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b ≤ a) :
    let q := cap p {z}ᶜ
    let m := ∑ x, put d i j 0 0 x
    (Fintype.card V : ℝ) * (chance p {z}ᶜ {z} t (put d i j a (b + 1)) -
        chance p {z}ᶜ {z} t (put d i j (a + 1) b)) =
      q ^ (m + b) * (1 - q) * (1 - q ^ (a - b)) := by
  exact BalancedNets.transfer_exact p z t ht d i j hij a b hab

theorem balanced_exists (V : Type*) [Fintype V] [Nonempty V] (m : ℕ) :
    ∃ c : V → ℕ, Balanced c ∧ ∑ i, c i = m := by
  exact BalancedNets.balanced_exists V m

theorem hit_extrema (p : Draw V) (S T : Finset V) (t : ℕ)
    (d c : V → ℕ) (i : V) (hc : Balanced c) (hm : ∑ x, d x = ∑ x, c x) :
    chance p S T t (pile i (∑ x, d x)) ≤ chance p S T t d ∧
      chance p S T t d ≤ chance p S T t c := by
  exact BalancedNets.hit_extrema p S T t d c i hc hm

theorem fraction_extrema (p : Draw V) (S : Finset V) (t : ℕ)
    (d c : V → ℕ) (i : V) (hc : Balanced c) (hm : ∑ x, d x = ∑ x, c x) :
    fraction p S t (pile i (∑ x, d x)) ≤ fraction p S t d ∧
      fraction p S t d ≤ fraction p S t c := by
  exact BalancedNets.fraction_extrema p S t d c i hc hm

theorem hit_endpoints (p : Draw V) (S T : Finset V) (hs : S.Nonempty) (ht : T.Nonempty)
    (hst : Disjoint S T) (hq : 0 < cap p Tᶜ) (hq' : cap p Tᶜ < 1)
    (t : ℕ) (htime : 0 < t) (d c : V → ℕ) (i : V)
    (hc : Balanced c) (hm : ∑ x, d x = ∑ x, c x) :
    (chance p S T t d = chance p S T t (pile i (∑ x, d x)) ↔ Concentrated d) ∧
    (chance p S T t d = chance p S T t c ↔ Balanced d) := by
  exact BalancedNets.hit_endpoints p S T hs ht hst hq hq' t htime d c i hc hm

theorem fraction_endpoints (p : Draw V) (S : Finset V) (hs : S.Nonempty) (x : V) (hx : x ∉ S)
    (hq : 0 < cap p {x}ᶜ) (hq' : cap p {x}ᶜ < 1) (t : ℕ) (htime : 0 < t)
    (d c : V → ℕ) (i : V) (hc : Balanced c) (hm : ∑ v, d v = ∑ v, c v) :
    (fraction p S t d = fraction p S t (pile i (∑ v, d v)) ↔ Concentrated d) ∧
    (fraction p S t d = fraction p S t c ↔ Balanced d) := by
  exact BalancedNets.fraction_endpoints p S hs x hx hq hq' t htime d c i hc hm

theorem fraction_transfer_interior (p : Draw V) (S : Finset V) (hs : S.Nonempty) (x : V)
    (hx : x ∉ S) (hq : 0 < cap p {x}ᶜ) (hq' : cap p {x}ᶜ < 1)
    (t : ℕ) (htime : 0 < t) (d : V → ℕ) (i j : V)
    (hij : i ≠ j) (a b : ℕ) (hab : b < a) :
    fraction p S t (put d i j (a + 1) b) <
      fraction p S t (put d i j a (b + 1)) := by
  exact BalancedNets.fraction_transfer_interior p S hs x hx hq hq' t htime d i j hij a b hab

theorem fraction_transfer_strict (p : Draw V) (hp : p.Full) (S : Finset V)
    (hs : S.Nonempty) (hproper : S ≠ Finset.univ) (t : ℕ) (htime : 0 < t)
    (d : V → ℕ) (i j : V) (hij : i ≠ j) (a b : ℕ) (hab : b < a) :
    fraction p S t (put d i j (a + 1) b) <
      fraction p S t (put d i j a (b + 1)) := by
  exact BalancedNets.fraction_transfer_strict p hp S hs hproper t htime d i j hij a b hab

theorem concentrated_chance (p : Draw V) (S T : Finset V) (hst : Disjoint S T) (t : ℕ)
    (ht : 0 < t) (i : V) (m : ℕ) :
    (Fintype.card V : ℝ) * chance p S T t (pile i m) =
      (S.card : ℝ) * (1 - cap p Tᶜ ^ m) := by
  exact BalancedNets.concentrated_chance p S T hst t ht i m

theorem uniform_minimum [Nonempty V] (S : Finset V) (t : ℕ)
    (ht : 0 < t) (i : V) (m : ℕ) :
    let N := (Fintype.card V : ℝ)
    let s := (S.card : ℝ)
    N ^ 2 * fraction (uniform V) S t (pile i m) =
      s * (N + (N - s) * (1 - ((N - 1) / N) ^ m)) := by
  exact BalancedNets.uniform_minimum S t ht i m

end BalancedNetsChallenge
