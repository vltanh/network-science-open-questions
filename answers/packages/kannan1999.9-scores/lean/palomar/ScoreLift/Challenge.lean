module

public import Mathlib.Data.Fin.Tuple.Sort

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Labelled tournament counts

A Boolean matrix records wins, with the first argument denoting the winner.
`Fiber s` keeps the tournament law and the prescribed labelled outdegrees.
`Tables r c` fixes the row and column sums of a binary matrix. Column rotations
leave outer tournaments and cyclic games within each column. The residue formula
counts the fixed games. Natural subtraction in `query` is truncated.

`paddedQuery` proves the size, realizability, doubled score bound and residue for
the original margins. In `reconstruct` the data are bounded equal-total margins,
even if no table realizes them. The exponent is fixed before the queries. The
result gives uniqueness of the count using all primes in an explicit interval.
The relations in §3 use reachability along wins and disjoint sets of players
at symmetric scores. In §4 the coefficient of a product over unordered pairs
counts the tournaments at a prescribed score vector. The staircase alternant
uses increasing exponents in both determinants, reversing the columns in the
usual quotient without changing it.
The list reduction generates labelled queries, recovers the count by a
finite sum and bounds the data sizes. The exponent of the band can be any
positive real. Sorted content gives the same count as a coefficient of the
staircase Schur polynomial. The complexity classes and input hardness theorem
belong to the manuscript.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ScoreLift

abbrev Arcs (V : Type) := V → V → Bool

def Tournament {V : Type} (F : Arcs V) : Prop :=
  (∀ x, F x x = false) ∧ (∀ x y, x ≠ y → F y x = !(F x y))

def wins {V : Type} [Fintype V] (F : Arcs V) (x : V) : ℕ :=
  ∑ y, (F x y).toNat

abbrev Fiber {V : Type} [Fintype V] (s : V → ℕ) :=
  {F : Arcs V // Tournament F ∧ wins F = s}

def stable {V G : Type} (τ : G → V → V) (F : Arcs V) : Prop :=
  ∀ g x y, F (τ g x) (τ g y) = F x y

abbrev Fixed {V G : Type} [Fintype V] (s : V → ℕ) (τ : G → V → V) :=
  {F : Fiber s // stable τ F.val}

def half (n : ℕ) := (n-1)/2

abbrev Cyclic (n : ℕ) [NeZero n] :=
  {D : Fin n → Bool // D 0 = false ∧ ∀ d, d ≠ 0 → D (-d) = !(D d)}

def regular (n : ℕ) : Fin n → ℕ := fun _ => half n

def orderWins (m : ℕ) : Arcs (Fin m) := fun i j => decide (j < i)

variable {m l p : ℕ}

abbrev Sheet (m l : ℕ) := Fin m → Fin l → Bool

def rows (X : Sheet m l) (i : Fin m) := ∑ j, (X i j).toNat

def cols (X : Sheet m l) (j : Fin l) := ∑ i, (X i j).toNat

abbrev Tables (r : Fin m → ℕ) (c : Fin l → ℕ) :=
  {X : Sheet m l // rows X = r ∧ cols X = c}

abbrev Players (m l p : ℕ) := Fin m ⊕ (Fin l × Fin p)

def query (p : ℕ) (r : Fin m → ℕ) (c : Fin l → ℕ) : Players m l p → ℕ
  | .inl i => i.val + p * r i
  | .inr (j,_) => half p + p * half l + (m - c j)

variable [NeZero p]

def rotate (m : ℕ) (g : Fin l → Fin p) : Players m l p → Players m l p
  | .inl i => .inl i
  | .inr (j,a) => .inr (j,a + g j)

def build (R : Arcs (Fin m)) (C : Arcs (Fin l)) (X : Sheet m l)
    (D : Fin l → Cyclic p) : Arcs (Players m l p)
  | .inl i, .inl k => R i k
  | .inl i, .inr (j,_) => X i j
  | .inr (j,_), .inl i => !(X i j)
  | .inr (j,a), .inr (k,b) => if j = k then (D j).val (b-a) else C j k

end ScoreLift

namespace ScoreLift

/-- One delimiter per entry followed by the unary magnitude. -/
def unaryLength (xs : List ℕ) : ℕ := xs.length + xs.sum

def balanced (r c : List ℕ) : Bool :=
  r.all (fun x => decide (x ≤ c.length)) && c.all (fun y => decide (y ≤ r.length)) &&
    (r.sum == c.sum)

def primeLimit (m n : ℕ) : ℕ := 32 * (m+n+2 + m*n + 2)^2

def primeList (m n : ℕ) : List ℕ :=
  (List.range (primeLimit m n + 1)).filter (fun p => decide (m+n+2 < p ∧ p.Prime))

def chosen (r c : List ℕ) : List ℕ :=
  if balanced r c && !r.isEmpty && !c.isEmpty then primeList r.length c.length else []

/-- Row labels followed by column labels in block order. -/
def asList {m l p : ℕ} (s : Players m l p → ℕ) : List ℕ :=
  let e : Players m l p ≃ Fin (m+l*p) :=
    (Equiv.sumCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finSumFinEquiv
  List.ofFn (s ∘ e.symm)

def scoresAt (k : ℕ) (r c : List ℕ) (p : ℕ) : List ℕ :=
  let b := (p^k-c.length)/2
  let z := p^k-c.length-b
  asList (query p (fun i => r.get i + b)
    (Fin.append (Fin.append c.get (fun _ : Fin b => r.length)) (fun _ : Fin z => 0)))

def batch (k : ℕ) (r c : List ℕ) : List (List ℕ) :=
  (chosen r c).map (scoresAt k r c)

/-- The inverse base includes the power of two and the complementary modulus. -/
def inverseBase (k M p : ℕ) : ℕ :=
  ((M / p % p) * Nat.powMod 2 (half (p^(k+1))) p) % p

def contribution (k M p a : ℕ) : ℕ :=
  (M / p) * Nat.powMod (inverseBase k M p) (p-2) p * (a % p)

def crtTerms (k : ℕ) (P answers : List ℕ) : List ℕ :=
  List.zipWith (contribution k P.prod) P answers

/-- The answers correspond to the score lists in batch order. -/
def decode (k : ℕ) (r c answers : List ℕ) : ℕ :=
  if balanced r c then
    if r.isEmpty || c.isEmpty then 1 else
      let P := chosen r c
      (crtTerms k P answers).sum % P.prod
  else 0

def queryCount (s : List ℕ) := Nat.card (Fiber s.get)

def band (s : List ℕ) (E : ℝ) : Prop :=
  ∀ i, |(s.get i : ℝ) - ((s.length:ℝ)-1)/2| ≤ E

/-- The sets have the same positive size and their scores differ by m. -/
def symmetricGroups (m : ℕ) (s : List ℕ) (E : ℝ) : Prop :=
  ∃ L H : Finset (Fin s.length), Disjoint L H ∧ 0 < #L ∧ #L = #H ∧
    ((#(L ∪ H)ᶜ : ℕ) : ℝ) ≤ E ∧
    (∀ i ∈ L, 2*s.get i + 1 + m = s.length) ∧ (∀ i ∈ H, 2*s.get i + 1 = s.length + m)

def promised (m : ℕ) (s : List ℕ) (E : ℝ) : Prop :=
  Nonempty (Fiber s.get) ∧ band s E ∧ symmetricGroups m s E ∧
    ∀ (F : Fiber s.get) (i j : Fin s.length),
      Relation.ReflTransGen (fun x y => F.val x y = true) i j

/-- Decreasing content, padded with all the zeros in the labelled input. -/
def content (s : List ℕ) : List ℕ :=
  List.ofFn (s.get ∘ Tuple.sortDesc s.get)

/-- Schur polynomial of staircase shape in n variables by the alternant formula.
Both determinants have their columns in increasing exponent order. -/
def stairSchur (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  let X := (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)
  Classical.epsilon fun P => (Matrix.vandermonde (fun i => X i ^ 2)).det =
    (Matrix.vandermonde X).det * P

def kostka (s : List ℕ) : ℕ :=
  ((stairSchur s.length).coeff (Finsupp.equivFunOnFinite.symm s.get)).toNat

end ScoreLift
-- END SHARED DEFINITIONS

open ScoreLift
open scoped Classical BigOperators

namespace ScoreLiftChallenge

theorem orbit {G V : Type} [AddGroup G] [Fintype V] {p a : ℕ} [Fact p.Prime]
    (size : Nat.card G = p^a) (s : V → ℕ) (τ : G → V → V)
    (zero : ∀ x, τ 0 x = x) (comp : ∀ g h x, τ (g+h) x = τ h (τ g x))
    (preserve : ∀ g x, s (τ g x) = s x) :
    Nat.card (Fiber s) ≡ Nat.card (Fixed s τ) [MOD p] := by sorry

theorem cycleDegree {n : ℕ} [NeZero n] (D : Cyclic n) (a : Fin n) :
    (∑ b, (D.val (b-a)).toNat) = half n := by sorry

theorem cycleCount {n : ℕ} [NeZero n] (odd : Odd n) :
    Nat.card (Cyclic n) = 2^half n := by sorry

theorem regularCount {p n k : ℕ} [Fact p.Prime] [NeZero n]
    (size : n = p^k) (odd : Odd n) :
    Nat.card (Fiber (regular n)) ≡ 2^half n [MOD p] := by sorry

theorem rowsForced {m : ℕ} (R : Arcs (Fin m)) (ok : Tournament R) :
    wins R = Fin.val ↔ R = orderWins m := by sorry

theorem blocks {m l p : ℕ} [NeZero p] (R : Arcs (Fin m)) (C : Arcs (Fin l))
    (X : Sheet m l) (D : Fin l → Cyclic p) (hr : Tournament R) (hc : Tournament C) :
    Tournament (build R C X D) ∧ stable (rotate m) (build R C X D) := by sorry

theorem shape {m l p : ℕ} [NeZero p] (F : Arcs (Players m l p)) (ok : Tournament F)
    (fix : stable (rotate m) F) :
    ∃ (R : Arcs (Fin m)) (C : Arcs (Fin l)) (X : Sheet m l) (D : Fin l → Cyclic p),
      Tournament R ∧ Tournament C ∧ F = build R C X D := by sorry

theorem totals {m l p : ℕ} [NeZero p] (R : Arcs (Fin m)) (C : Arcs (Fin l))
    (X : Sheet m l) (D : Fin l → Cyclic p) (hc : Tournament C) :
    (∀ i, wins (build R C X D) (.inl i) = wins R i + p * rows X i) ∧
    (∀ j a, wins (build R C X D) (.inr (j,a)) = half p + p * wins C j + (m - cols X j)) := by sorry

theorem scores {m l p : ℕ} [NeZero p] (R : Arcs (Fin m)) (C : Arcs (Fin l))
    (X : Sheet m l) (D : Fin l → Cyclic p) (hr : Tournament R) (hc : Tournament C)
    (r : Fin m → ℕ) (c : Fin l → ℕ) (hp : m < p) (bounds : ∀ j, c j ≤ m) :
    wins (build R C X D) = query p r c ↔
      R = orderWins m ∧ wins C = regular l ∧ rows X = r ∧ cols X = c := by sorry

theorem factor {m l p : ℕ} [NeZero p] [Fact p.Prime] (r : Fin m → ℕ) (c : Fin l → ℕ)
    (hp : m < p) (odd : Odd p) (bounds : ∀ j, c j ≤ m) :
    Nat.card (Fiber (query p r c)) ≡ Nat.card (Tables r c) *
      Nat.card (Fiber (regular l)) * (2^half p)^l [MOD p] := by sorry

theorem congruence {m l p k : ℕ} [NeZero p] [NeZero l] [Fact p.Prime]
    (r : Fin m → ℕ) (c : Fin l → ℕ) (hp : m < p) (odd : Odd p)
    (bounds : ∀ j, c j ≤ m) (size : l = p^k) :
    Nat.card (Fiber (query p r c)) ≡ 2^half (p*l) * Nat.card (Tables r c) [MOD p] := by sorry

theorem close {m l p : ℕ} (r : Fin m → ℕ) (c : Fin l → ℕ)
    (hp : m < p) (odd : Odd p) (ol : Odd l)
    (near : ∀ i, r i ≤ half l + p ∧ half l ≤ r i + p) (v : Players m l p) :
    2 * query p r c v + 1 ≤ m + l*p + 4*p^2 ∧
    m + l*p ≤ 2 * query p r c v + 1 + 4*p^2 := by sorry

theorem recover {m l : ℕ} (r : Fin m → ℕ) (c : Fin l → ℕ)
    (primes : Finset ℕ) (valid : ∀ p ∈ primes, Nat.Prime p ∧ 2 < p)
    (big : 2^(m*l) < ∏ p ∈ primes, p) (e : ℕ → ℕ) (y : ℕ)
    (small : y ≤ 2^(m*l))
    (res : ∀ p ∈ primes, 2^(e p) * y ≡ 2^(e p) * Nat.card (Tables r c) [MOD p]) :
    y = Nat.card (Tables r c) := by sorry

theorem feasible {V : Type} [Fintype V] (s : V → ℕ) (d : ℕ)
    (total : 2 * (∑ v, s v) + Fintype.card V = Fintype.card V ^ 2)
    (width : 2 * d ≤ Fintype.card V)
    (near : ∀ v, 2 * s v + 1 ≤ Fintype.card V + d ∧ Fintype.card V ≤ 2 * s v + 1 + d) :
    Nonempty (Fiber s) := by sorry

theorem padCount {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (b z : ℕ) :
    Nat.card (Tables (fun i => r i + b)
      (Fin.append (Fin.append c (fun _ : Fin b => m)) (fun _ : Fin z => 0))) =
      Nat.card (Tables r c) := by sorry

theorem paddedQuery {m n p k : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hr : ∀ i, r i ≤ n) (hc : ∀ j, c j ≤ m) (total : ∑ i, r i = ∑ j, c j)
    (prime : p.Prime) (odd : Odd p) (hp : m < p) (hn : n < p) (hk : 3 ≤ k) :
    let b := (p ^ k - n) / 2
    let z := p ^ k - n - b
    let s := query p (fun i => r i + b)
      (Fin.append (Fin.append c (fun _ : Fin b => m)) (fun _ : Fin z => 0))
    let N := m + p ^ (k+1)
    Fintype.card (Players m (n+b+z) p) = N ∧ Nonempty (Fiber s) ∧
      (∀ v, 2 * s v + 1 ≤ N + 4*p^2 ∧ N ≤ 2 * s v + 1 + 4*p^2) ∧
      Nat.card (Fiber s) ≡ 2^half (p^(k+1)) * Nat.card (Tables r c) [MOD p] := by sorry

theorem supply (A t : ℕ) :
    t < #((Ioc A (32 * (A + t + 2)^2)).filter Nat.Prime) := by sorry

theorem reconstruct {m n k : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hr : ∀ i, r i ≤ n) (hc : ∀ j, c j ≤ m) (total : ∑ i, r i = ∑ j, c j) (hk : 3 ≤ k) :
    let A := m + n + 2
    let P := (Ioc A (32 * (A + m*n + 2)^2)).filter Nat.Prime
    let ask := fun p : ℕ =>
      let b := (p ^ k - n) / 2
      let z := p ^ k - n - b
      query p (fun i => r i + b)
        (Fin.append (Fin.append c (fun _ : Fin b => m)) (fun _ : Fin z => 0))
    (∀ p ∈ P, Nonempty (Fiber (ask p)) ∧
      ∀ v, 2 * ask p v + 1 ≤ m + p^(k+1) + 4*p^2 ∧
        m + p^(k+1) ≤ 2 * ask p v + 1 + 4*p^2) ∧
    ∀ y : ℕ, y ≤ 2^(m*n) →
      (∀ p ∈ P, Nat.card (Fiber (ask p)) ≡ 2^half (p^(k+1)) * y [MOD p]) →
      y = Nat.card (Tables r c) := by sorry

theorem connected {V : Type} [Fintype V] (s : V → ℕ) (d : ℕ)
    (width : 2 * d < Fintype.card V)
    (near : ∀ v, 2 * s v + 1 ≤ Fintype.card V + d ∧ Fintype.card V ≤ 2 * s v + 1 + d)
    (F : Fiber s) (x y : V) :
    Relation.ReflTransGen (fun i j => F.val i j = true) x y := by sorry

theorem split {m n p k : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (pm : 0 < m) (odd : Odd p) (hp : m < p) (hn : n < p) (hk : 3 ≤ k) :
    let b := (p ^ k - n) / 2
    let z := p ^ k - n - b
    let s := query p (fun i => r i + b)
      (Fin.append (Fin.append c (fun _ : Fin b => m)) (fun _ : Fin z => 0))
    let N := m + p ^ (k+1)
    ∃ L H : Finset (Players m (n+b+z) p),
      Disjoint L H ∧ #L = b*p ∧ #H = b*p ∧ 0 < b ∧
      #(L ∪ H)ᶜ = m + p*n + p*(z-b) ∧ #(L ∪ H)ᶜ < p^2 + 2*p ∧
      (∀ v ∈ L, 2*s v + 1 + m = N) ∧ (∀ v ∈ H, 2*s v + 1 = N + m) := by sorry

theorem coefficient {V : Type} [Fintype V] [LinearOrder V] (s : V → ℕ) :
    (∏ e ∈ (univ : Finset (V × V)).filter (fun e => e.1 < e.2),
        (MvPolynomial.X e.1 + MvPolynomial.X e.2 : MvPolynomial V ℕ)).coeff
      (Finsupp.equivFunOnFinite.symm s) = Nat.card (Fiber s) := by sorry

theorem staircase (n : ℕ) :
    let X := (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)
    let U := (Matrix.vandermonde (fun i => X i ^ 2)).det
    let V := (Matrix.vandermonde X).det
    V ≠ 0 ∧ ∃ P : MvPolynomial (Fin n) ℤ,
      U = V * P ∧ (∀ Q, U = V * Q → Q = P) ∧
      P = (∏ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
        (X e.1 + X e.2)) ∧
      ∀ s : Fin n → ℕ, P.coeff (Finsupp.equivFunOnFinite.symm s) =
        (Nat.card (Fiber s) : ℤ) := by sorry

theorem batchData (k : ℕ) (hk : 3 ≤ k) (r c : List ℕ)
    (hr : 0 < r.length) (hc : 0 < c.length) (hb : balanced r c = true) :
    let m := r.length
    let n := c.length
    let P := chosen r c
    m*n < P.length ∧ 2^(m*n) < P.prod ∧
      ∀ p ∈ P, let s := scoresAt k r c p
        s.length = m+p^(k+1) ∧ promised m s (2*(p:ℝ)^2) ∧
        queryCount s ≡ 2^half (p^(k+1)) * Nat.card (Tables r.get c.get) [MOD p] := by sorry

theorem batchRecovery (k : ℕ) (hk : 3 ≤ k) (r c : List ℕ) (oracle : List ℕ → ℕ)
    (ho : ∀ s ∈ batch k r c, oracle s = queryCount s) :
    decode k r c ((batch k r c).map oracle) = Nat.card (Tables r.get c.get) := by sorry

theorem batchSizes (k : ℕ) (hk : 3 ≤ k) (r c answers : List ℕ) :
    let t := unaryLength r + unaryLength c
    let U := 32 * (t+2)^4
    let N := t + U^(k+1)
    let P := chosen r c
    let B := batch k r c
    P.Nodup ∧ B.length = P.length ∧ P.length ≤ U ∧
      (B.map unaryLength).sum ≤ U*N^2 ∧
      (B.map (fun s => (queryCount s).size)).sum ≤ U*(N^2+1) ∧
      (∀ s ∈ B, s.length ≤ N ∧ (queryCount s).size ≤ s.length.choose 2 + 1) ∧
      P.prod.size ≤ U^2+1 ∧ (crtTerms k P answers).sum.size ≤ 4*U^2+1 ∧
      ∀ p ∈ P, p.Prime ∧ r.length+c.length+2 < p ∧ p ≤ primeLimit r.length c.length ∧
        p ≤ U ∧ (2^half (p^(k+1)) : ℕ).size ≤ N+1 ∧
        ((inverseBase k P.prod p)^(p-2)).size ≤ U^2+1 := by sorry

theorem batchBand (α : ℝ) (hα : 0 < α) :
    ∃ k : ℕ, 3 ≤ k ∧ ((k:ℝ)+1)*α ≥ 3 ∧
      (∀ r c, ∀ s ∈ batch k r c, promised r.length s ((s.length:ℝ)^α)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ r c, ∀ s ∈ batch k r c, M ≤ s.length →
        promised r.length s (ε*(s.length:ℝ)^α)) ∧
      ∀ (oracle : List ℕ → ℕ),
        (∀ s, Nonempty (Fiber s.get) → band s ((s.length:ℝ)^α) → oracle s = queryCount s) →
        ∀ r c, decode k r c ((batch k r c).map oracle) = Nat.card (Tables r.get c.get) := by sorry

theorem contentCount (s : List ℕ) :
    Antitone (content s).get ∧ (content s).length = s.length ∧
    unaryLength (content s) = unaryLength s ∧
    (∀ E : ℝ, band s E → band (content s) E) ∧
    kostka (content s) = queryCount s := by sorry

theorem kostkaRecovery (α : ℝ) (hα : 0 < α) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ (oracle : List ℕ → ℕ),
      (∀ z : List ℕ, Antitone z.get → 0 < kostka z → band z ((z.length:ℝ)^α) →
          oracle z = kostka z) →
        ∀ r c, decode k r c (((batch k r c).map content).map oracle) =
          Nat.card (Tables r.get c.get) := by sorry

end ScoreLiftChallenge
