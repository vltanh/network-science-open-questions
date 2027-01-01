module

public import ScoreLift.Balance
public import ScoreLift.Staircase
public import ScoreLift.Primes
public import ScoreLift.Content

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

theorem feasible {V : Type} [Fintype V] (s : V → ℕ) (d : ℕ)
    (total : 2 * (∑ v, s v) + Fintype.card V = Fintype.card V ^ 2)
    (width : 2 * d ≤ Fintype.card V)
    (near : ∀ v, 2 * s v + 1 ≤ Fintype.card V + d ∧ Fintype.card V ≤ 2 * s v + 1 + d) :
    Nonempty (Fiber s) := by
  exact ScoreLift.feasible s d total width near

theorem padCount {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (b z : ℕ) :
    Nat.card (Tables (fun i => r i + b)
      (Fin.append (Fin.append c (fun _ : Fin b => m)) (fun _ : Fin z => 0))) =
      Nat.card (Tables r c) := by
  exact ScoreLift.padCount r c b z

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
      Nat.card (Fiber s) ≡ 2^half (p^(k+1)) * Nat.card (Tables r c) [MOD p] := by
  exact ScoreLift.paddedQuery r c hr hc total prime odd hp hn hk

theorem supply (A t : ℕ) :
    t < #((Ioc A (32 * (A + t + 2)^2)).filter Nat.Prime) := by
  exact ScoreLift.supply A t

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
      y = Nat.card (Tables r c) := by
  exact ScoreLift.reconstruct r c hr hc total hk

theorem connected {V : Type} [Fintype V] (s : V → ℕ) (d : ℕ)
    (width : 2 * d < Fintype.card V)
    (near : ∀ v, 2 * s v + 1 ≤ Fintype.card V + d ∧ Fintype.card V ≤ 2 * s v + 1 + d)
    (F : Fiber s) (x y : V) :
    Relation.ReflTransGen (fun i j => F.val i j = true) x y := by
  exact ScoreLift.connected s d width near F x y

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
      (∀ v ∈ L, 2*s v + 1 + m = N) ∧ (∀ v ∈ H, 2*s v + 1 = N + m) := by
  exact ScoreLift.split r c pm odd hp hn hk

theorem coefficient {V : Type} [Fintype V] [LinearOrder V] (s : V → ℕ) :
    (∏ e ∈ (univ : Finset (V × V)).filter (fun e => e.1 < e.2),
        (MvPolynomial.X e.1 + MvPolynomial.X e.2 : MvPolynomial V ℕ)).coeff
      (Finsupp.equivFunOnFinite.symm s) = Nat.card (Fiber s) := by
  exact ScoreLift.coefficient s

theorem staircase (n : ℕ) :
    let X := (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)
    let U := (Matrix.vandermonde (fun i => X i ^ 2)).det
    let V := (Matrix.vandermonde X).det
    V ≠ 0 ∧ ∃ P : MvPolynomial (Fin n) ℤ,
      U = V * P ∧ (∀ Q, U = V * Q → Q = P) ∧
      P = (∏ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
        (X e.1 + X e.2)) ∧
      ∀ s : Fin n → ℕ, P.coeff (Finsupp.equivFunOnFinite.symm s) =
        (Nat.card (Fiber s) : ℤ) := by
  exact ScoreLift.staircase n

theorem batchData (k : ℕ) (hk : 3 ≤ k) (r c : List ℕ)
    (hr : 0 < r.length) (hc : 0 < c.length) (hb : balanced r c = true) :
    let m := r.length
    let n := c.length
    let P := chosen r c
    m*n < P.length ∧ 2^(m*n) < P.prod ∧
      ∀ p ∈ P, let s := scoresAt k r c p
        s.length = m+p^(k+1) ∧ promised m s (2*(p:ℝ)^2) ∧
        queryCount s ≡ 2^half (p^(k+1)) * Nat.card (Tables r.get c.get) [MOD p] := by
  exact ScoreLift.batchData k hk r c hr hc hb

theorem batchRecovery (k : ℕ) (hk : 3 ≤ k) (r c : List ℕ) (oracle : List ℕ → ℕ)
    (ho : ∀ s ∈ batch k r c, oracle s = queryCount s) :
    decode k r c ((batch k r c).map oracle) = Nat.card (Tables r.get c.get) := by
  exact ScoreLift.batchRecovery k hk r c oracle ho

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
        ((inverseBase k P.prod p)^(p-2)).size ≤ U^2+1 := by
  exact ScoreLift.batchSizes k hk r c answers

theorem batchBand (α : ℝ) (hα : 0 < α) :
    ∃ k : ℕ, 3 ≤ k ∧ ((k:ℝ)+1)*α ≥ 3 ∧
      (∀ r c, ∀ s ∈ batch k r c, promised r.length s ((s.length:ℝ)^α)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ r c, ∀ s ∈ batch k r c, M ≤ s.length →
        promised r.length s (ε*(s.length:ℝ)^α)) ∧
      ∀ (oracle : List ℕ → ℕ),
        (∀ s, Nonempty (Fiber s.get) → band s ((s.length:ℝ)^α) → oracle s = queryCount s) →
        ∀ r c, decode k r c ((batch k r c).map oracle) = Nat.card (Tables r.get c.get) := by
  exact ScoreLift.batchBand α hα

theorem contentCount (s : List ℕ) :
    Antitone (content s).get ∧ (content s).length = s.length ∧
    unaryLength (content s) = unaryLength s ∧
    (∀ E : ℝ, band s E → band (content s) E) ∧
    kostka (content s) = queryCount s := by
  exact ScoreLift.contentCount s


theorem kostkaRecovery (α : ℝ) (hα : 0 < α) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ (oracle : List ℕ → ℕ),
      (∀ z : List ℕ, Antitone z.get → 0 < kostka z → band z ((z.length:ℝ)^α) →
          oracle z = kostka z) →
        ∀ r c, decode k r c (((batch k r c).map content).map oracle) =
          Nat.card (Tables r.get c.get) := by
  exact ScoreLift.kostkaRecovery α hα

end ScoreLiftChallenge
