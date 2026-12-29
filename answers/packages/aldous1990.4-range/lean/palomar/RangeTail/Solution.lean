module

public import RangeTail.Certificate
public import RangeTail.Concave
public import RangeTail.Cycle
public import RangeTail.Rigidity
public import RangeTail.Entropy
public import RangeTail.Rare
public import RangeTail.Sharp

public section
open Finset
open RangeTail
open Real (exp log)
open scoped Classical

namespace RangeTailChallenge

theorem concentration {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (m : ℕ) (d x : ℝ) (hm : 0 < m) (hd : 0 < d) (hx : 0 ≤ x)
    (hn : ∀ ω, 0 ≤ μ ω) (ht : ∑ ω, μ ω = 1) (hb : ∀ i < m, ∀ ω, |X i ω| ≤ d)
    (hc : ∀ i < m, ∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) →
      (∀ u v, (∀ j < i, X j u = X j v) → w u = w v) →
      ∑ ω, μ ω * w ω * X i ω ≤ 0) :
    (∑ ω ∈ univ.filter (fun ω => x ≤ ∑ i ∈ range m, X i ω), μ ω) ≤
      Real.exp (-(x ^ 2) / (2 * m * d ^ 2)) := by
  exact RangeTail.concentration μ X m d x hm hd hx hn ht hb hc

theorem mass_charge (ρ b a d x y z : ℝ) (hr : 0 < ρ) (hb : 0 < b)
    (ha : ρ ≤ a) (hd : 0 ≤ d) (hu : d * ρ ≤ 1) (hx : b < x)
    (hy : 0 ≤ y) (hxy : x * y ≤ (ρ * b / 2)^2) :
    z ≤ 3 * |z - a * x| + 2 * |z - d * y| := by
  exact RangeTail.mass_charge ρ b a d x y z hr hb ha hd hu hx hy hxy

theorem choose_scale {I V : Type} [Fintype I] [Fintype V] (D : I → V → ℝ)
    (w : I → ℝ) (B r : ℝ) (hd : ∀ i v, 0 ≤ D i v)
    (hB : ∀ v, ∑ i, D i v ≤ B) (hw : ∀ i, 0 < w i)
    (hr : (Fintype.card V : ℝ) * B < r * ∑ i, w i) :
    ∃ i, ((univ.filter fun v => w i < D i v).card : ℝ) ≤ r := by
  exact RangeTail.choose_scale D w B r hd hB hw hr

theorem weight_power (p : ℕ → ℝ) (m : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hp : ∀ i < m, 0 ≤ p i ∧ a * p i < 1) :
    0 < weight p a m ∧ weight p a m ≤ (Z p m) ^ a := by
  exact RangeTail.weight_power p m a ha hp

theorem survival (p U B Y : ℕ → ℝ) (m : ℕ) (a η : ℝ)
    (ha : 1 ≤ a) (he : 0 < η) (hp : ∀ i < m, 0 ≤ p i ∧ a * p i < 1)
    (h0 : U 0 = 1) (hU : ∀ i ≤ m, 0 ≤ U i ∧ U i ≤ 1)
    (hB : ∀ i < m, U i ≤ B i) (hY : ∀ i < m, Y i ≤ U i - U (i+1)) :
    weight p a m ≤ U m + η ^ (a - 1) + loss p U B Y m +
      weight p a m * deviation p B Y η m := by
  exact RangeTail.survival p U B Y m a η ha he hp h0 hU hB hY

theorem profile_le {V : Type} [Fintype V] (p : V → ℕ → ℝ) (m : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a * b < 1)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hm : ∀ i < m, ∑ v, p v i ≤ 1) :
    profile (Fintype.card V) m a b ≤ ∑ v, weight (p v) a m := by
  exact RangeTail.profile_le p m a b ha hab hp hm

theorem thinning {V : Type} [Fintype V] (f : ℕ → V → ℝ) (M : V → ℝ)
    (s : Finset ℕ) (q c : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ∃ u ⊆ s, score M (mixed q f s) - c * q * s.card ≤
      score M (fun v => ∏ i ∈ u, f i v) - c * u.card := by
  exact RangeTail.thinning f M s q c hq hu

theorem sparse_test {V : Type} [Fintype V] (p : V → ℕ → ℝ) (M : V → ℝ)
    (m : ℕ) (a b c r K : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a * b < 1)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hM : ∀ w : V → ℝ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) → score M w ≤ K)
    (h : r + c * (a * b) * m < score M (fun v => weight (p v) a m)) :
    ∃ u ⊆ range m, (u.card : ℝ) ≤ K / c ∧ r < score M (test p b u) := by
  exact RangeTail.sparse_test p M m a b c r K ha hb hab hc hr hp hM h

theorem certificate {V : Type} [Fintype V] (p U B Y : V → ℕ → ℝ) (m : ℕ)
    (a b η c r K : ℝ) (ha : 1 ≤ a) (hb : 0 < b) (hab : a * b < 1)
    (he : 0 < η) (hc : 0 < c) (hr : 0 ≤ r)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hm : ∀ i < m, ∑ v, p v i ≤ 1)
    (h0 : ∀ v, U v 0 = 1) (hU : ∀ v, ∀ i ≤ m, 0 ≤ U v i ∧ U v i ≤ 1)
    (hB : ∀ v, ∀ i < m, U v i ≤ B v i)
    (hY : ∀ v, ∀ i < m, Y v i ≤ U v i - U v (i+1))
    (hM : ∀ w : V → ℝ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
      score (fun v => deviation (p v) (B v) (Y v) η m) w ≤ K)
    (h : (∑ v, U v m) + Fintype.card V * η ^ (a - 1) +
      (∑ v, loss (p v) (U v) (B v) (Y v) m) + r + c * (a * b) * m <
      profile (Fintype.card V) m a b) :
    ∃ u ⊆ range m, (u.card : ℝ) ≤ K / c ∧
      r < score (fun v => deviation (p v) (B v) (Y v) η m) (test p b u) := by
  exact RangeTail.certificate p U B Y m a b η c r K ha hb hab he hc hr hp hm h0 hU hB hY hM h

theorem poissonTangent (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      ∀ (k : V → ℕ) (a w : V → ℝ), (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
      prob μ (fun ω => ε * Fintype.card V < excess X m k a w ω) ≤
        Real.exp (-c * Fintype.card V) := by
  exact RangeTail.poissonTangent A ε hA hε

theorem commonCap (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      prob μ (fun ω => ∃ i ≤ m, ∃ k : ℕ,
        Fintype.card V * poissonCap k ((i : ℝ) / Fintype.card V) + ε * Fintype.card V <
          ∑ v, (min k (visits X i ω v) : ℕ)) ≤ Real.exp (-c * Fintype.card V) := by
  exact RangeTail.commonCap A ε hA hε

theorem aldous (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V →
      prob μ (fun ω => ∃ m ≤ T, (1 + ε) * Fintype.card V *
        (1 - Real.exp (-(m : ℝ) / Fintype.card V)) < discovered X m ω) ≤
        Real.exp (-c * Fintype.card V) := by
  exact RangeTail.aldous ε hε

theorem dominatedRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
    ∀ (T : ℕ) (ν π : V → ℝ) (P : V → V → ℝ),
      Law ν → Law π → (∀ x, Law (P x)) → (∀ x y, π x * P x y = π y * P y x) →
      n₀ ≤ Fintype.card V → (∀ x, ν x ≤ Real.exp (c * Fintype.card V) * π x) →
      prob (wordMass ν P (fun _ => False) T) (fun ω => ∃ m ≤ T,
        (1 + ε) * Fintype.card V * (1 - Real.exp (-(m : ℝ) / Fintype.card V)) <
          discovered (coord V T) m ω) ≤ Real.exp (-c * Fintype.card V) := by
  exact RangeTail.dominatedRange ε hε

theorem symmetricRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
    ∀ (T : ℕ) (ν : V → ℝ) (P : V → V → ℝ),
      Law ν → (∀ x, Law (P x)) → (∀ x y, P x y = P y x) → n₀ ≤ Fintype.card V →
      prob (wordMass ν P (fun _ => False) T) (fun ω => ∃ m ≤ T,
        (1 + ε) * Fintype.card V * (1 - Real.exp (-(m : ℝ) / Fintype.card V)) <
          discovered (coord V T) m ω) ≤ Real.exp (-c * Fintype.card V) := by
  exact RangeTail.symmetricRange ε hε

theorem graphRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
    ∀ (T : ℕ) (ν : V → ℝ) (E : V → V → Prop),
      Law ν → (∀ x, ¬ E x x) → (∀ x y, E x y → E y x) → n₀ ≤ Fintype.card V →
      prob (wordMass ν (simpleWalk E) (fun _ => False) T) (fun ω => ∃ m ≤ T,
        (1 + ε) * Fintype.card V * (1 - Real.exp (-(m : ℝ) / Fintype.card V)) <
          discovered (coord V T) m ω) ≤ Real.exp (-c * Fintype.card V) := by
  exact RangeTail.graphRange ε hε

theorem iidLowerTail (V : Type) [Fintype V] [Nonempty V] (T : ℕ) (hT : 0 < T)
    (x : ℝ) (hx : 0 ≤ x) :
    prob (wordMass (fun _ : V => 1 / Fintype.card V)
      (fun _ _ => 1 / Fintype.card V) (fun _ => False) T) (fun ω =>
      (discovered (coord V T) T ω : ℝ) ≤
        Fintype.card V * (1 - Real.exp (-(T : ℝ) / Fintype.card V)) - x) ≤
      Real.exp (-(x^2) / (2*T)) := by
  exact RangeTail.iidLowerTail V T hT x hx

theorem rareStart (n : ℕ) (hn : 1 < n) (δ : ℝ) (hδ : 0 < δ) [NeZero n] :
    ∃ (ν π : Fin n → ℝ) (P : Fin n → Fin n → ℝ),
      Law ν ∧ Law π ∧ (∀ x, 0 < π x) ∧ (∀ x, Law (P x)) ∧
      (∀ x y, π x * P x y = π y * P y x) ∧
      1 - δ ≤ prob (wordMass ν P (fun _ => False) n) (fun ω =>
        (1 + 1/4) * n * (1 - Real.exp (-1)) <
          (discovered (coord (Fin n) n) n ω : ℝ)) := by
  exact RangeTail.rareStart n hn δ hδ

theorem poissonComparison (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      ∀ ν : Ω → ℝ, Law ν → (∀ ω, 0 < ν ω → 0 < μ ω) →
      entropy ν μ ≤ c * Fintype.card V → ∀ k : V → ℕ,
      (∑ v, max 0 (capDiff ν X m (k v) v)) ≤ ε * Fintype.card V := by
  exact RangeTail.poissonComparison A ε hA hε

theorem rewardUpper (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (m : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X m π P R →
      n₀ ≤ Fintype.card V → (m : ℝ) ≤ A * Fintype.card V →
      ∀ (J : Type) [Fintype J] (k : V → J → ℕ) (w : V → J → ℝ),
      (∀ v j, 0 ≤ w v j) → (∀ v, ∑ j, w v j ≤ 1) →
      prob μ (fun ω => ∀ a : V → ℝ, (∀ v, 0 ≤ a v) → ∑ v, a v = m →
        (∑ v, ∑ j, w v j * poissonCap (k v j) (a v)) + ε * Fintype.card V <
          ∑ v, ∑ j, w v j * (min (k v j) (visits X m ω v) : ℕ)) ≤
        Real.exp (-c * Fintype.card V) := by
  exact RangeTail.rewardUpper A ε hA hε

theorem wordWalk (V : Type) [Fintype V] [Nonempty V] (T : ℕ) (π : V → ℝ)
    (P : V → V → ℝ) (R : ℕ → Prop) (hπ : Law π) (hp : ∀ x, Law (P x))
    (hb : ∀ x y, π x * P x y = π y * P y x) :
    Walk (wordMass π P R T) (coord V T) T π P R := by
  exact RangeTail.wordWalk V T π P R hπ hp hb

theorem aldousStart (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V → ∀ x : V, Real.exp (-c * Fintype.card V) ≤ π x →
      prob μ (fun ω => X 0 ω = x ∧ ∃ m ≤ T, (1 + ε) * Fintype.card V *
        (1 - Real.exp (-(m : ℝ) / Fintype.card V)) < discovered X m ω) ≤
        π x * Real.exp (-c * Fintype.card V) := by
  exact RangeTail.aldousStart ε hε

theorem aldousSymmetric (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (P : V → V → ℝ),
      Walk μ X T (fun _ => 1 / Fintype.card V) P (fun _ => False) →
      n₀ ≤ Fintype.card V → ∀ x : V,
      prob μ (fun ω => X 0 ω = x ∧ ∃ m ≤ T, (1 + ε) * Fintype.card V *
        (1 - Real.exp (-(m : ℝ) / Fintype.card V)) < discovered X m ω) ≤
        (1 / Fintype.card V : ℝ) * Real.exp (-c * Fintype.card V) := by
  exact RangeTail.aldousSymmetric ε hε

theorem iidRewardLower (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
    (m : ℕ) (hm : 0 < m) (π : V → ℝ) (hπ : Law π)
    (k : V → J → ℕ) (w : V → J → ℝ)
    (hw : ∀ v j, 0 ≤ w v j) (ht : ∀ v, ∑ j, w v j ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) :
    prob (wordMass π (fun _ => π) (fun _ => False) m) (fun ω =>
      (∑ v, ∑ j, w v j * (min (k v j) (visits (coord V m) m ω v) : ℕ)) ≤
        (∑ v, ∑ j, w v j * poissonCap (k v j) (m * π v)) - x) ≤
      Real.exp (-(x^2)/(2*m)) := by
  exact RangeTail.iidRewardLower V J m hm π hπ k w hw ht x hx

theorem capDecomposition (f : ℕ → ℝ) (m : ℕ) (h0 : f 0 = 0) (h1 : f 1 ≤ 1)
    (hinc : ∀ i, f i ≤ f (i+1))
    (hdec : ∀ i, f (i+2) - f (i+1) ≤ f (i+1) - f i) :
    ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j ≤ 1) ∧
      ∀ x : ℕ, f (min m x) = ∑ j, w j * (min (j.val+1) x : ℕ) := by
  exact RangeTail.capDecomposition f m h0 h1 hinc hdec

theorem relativeCaps (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V →
      prob μ (fun ω => ∃ m ≤ T, ∃ k : ℕ,
        (1 + ε) * Fintype.card V * poissonCap k ((m : ℝ) / Fintype.card V) <
          ∑ v, (min k (visits X m ω v) : ℕ)) ≤ Real.exp (-c * Fintype.card V) := by
  exact RangeTail.relativeCaps ε hε

theorem concaveRange (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (V Ω : Type) [Fintype V] [Fintype Ω],
    ∀ (μ : Ω → ℝ) (X : ℕ → Ω → V) (T : ℕ) (π : V → ℝ)
      (P : V → V → ℝ) (R : ℕ → Prop), Walk μ X T π P R →
      n₀ ≤ Fintype.card V →
      prob μ (fun ω => ∃ m ≤ T, ∃ f : ℕ → ℝ, f 0 = 0 ∧
        (∀ i, f i ≤ f (i+1)) ∧ (∀ i, f (i+2) - f (i+1) ≤ f (i+1) - f i) ∧
        (1 + ε) * Fintype.card V * (∑ j ∈ range m,
          (f (j+1) - f j) * (1 - cdf (j+1) ((m : ℝ) / Fintype.card V))) <
          ∑ v, f (visits X m ω v)) ≤ Real.exp (-c * Fintype.card V) := by
  exact RangeTail.concaveRange ε hε

theorem delayed_tail {Ω : Type} [Fintype Ω] {μ : Ω → ℝ}
    {D : ℕ → Ω → ℝ} {u m : ℕ} {ρ A n : ℝ}
    (hμ : Law μ) (hu : 0 < u) (hA : 1 ≤ A) (hm : (m : ℝ) ≤ A * n)
    (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hb : ∀ i < m, ∀ ω, |D i ω| ≤ 2) (hc : Delayed μ D m (2*u)) :
    prob μ (fun ω => ρ * n < ∑ i ∈ range m, D i ω) ≤ exp (-rate A ρ u * n) := by
  exact RangeTail.delayed_tail hμ hu hA hm hr hr1 hb hc

theorem charge_sum {V Ω : Type} (X : ℕ → Ω → V)
    (m K : ℕ) (S : Finset ℕ) (ω : Ω) :
    ∑ u ∈ S, ∑ i ∈ range m, charge X m K u i ω ≤ m * K := by
  exact RangeTail.charge_sum X m K S ω

theorem reverse_identity {V Ω : Type} [Fintype V] (s : Forecast V Ω)
    [Fintype Ω] {μ : Ω → ℝ} {m : ℕ}
    (h : Walk μ s.X m s.π s.P s.R) {i : ℕ} (hi : i < m)
    (hl : 2*s.u ≤ i) (f : Ω → ℝ) (hf : Future s.X m i f) :
    ∑ ω, μ ω * f ω * (hit (s.X i ω) (s.X (i-2*s.u) ω) : ℝ) =
      ∑ ω, μ ω * f ω * s.raw i ω (s.X i ω) := by
  exact RangeTail.Forecast.reverse_identity s h hi hl f hf

theorem potential (m d k x : ℕ) (p : ℕ → ℝ) (y : ℕ → ℕ) {a b β : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β) (hp : ∀ i < m, 0 ≤ p i ∧ p i ≤ β)
    (hy : ∀ i < m, y i ≤ 1) (hx : ∑ i ∈ range m, y i ≤ x) :
    gap k a x ≤ ((residual k y m : ℝ) - ↑(k-x)) +
      2 * |(∑ i ∈ range m, p i) - b| + β * ∑ i ∈ range m, p i + β * (d * k) +
      ∑ i ∈ range m, (factor d k b p y i - cdf k a) * ((y i : ℝ) - p i) := by
  exact RangeTail.potential m d k x p y ha hb hβ hp hy hx

theorem budget_cover {V D : Type} [Fintype V] [Fintype D]
    (T : D → V → ℝ) (g : ℕ → D) (m : ℕ) {q δ ρ A : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hδA : 2 * δ * A ≤ ρ^2) (hm : (m : ℝ) ≤ A * Fintype.card V)
    (hp : ∀ i < m, ∀ v, 0 ≤ T (g i) v ∧ T (g i) v ≤ q * δ)
    (hs : ∀ i < m, ∑ v, T (g i) v ≤ 1) :
    ∃ f : D → Fin (m+1), (length f : ℝ) ≤ 2 * q * m ∧
      ∑ v, |(∑ i ∈ range m, T (g i) v) - budget T q f v| ≤ ρ * Fintype.card V := by
  exact RangeTail.budget_cover T g m hq hq1 hδ hρ hδA hm hp hs

theorem cover_bound (D : Type) [Fintype D] (m : ℕ) (q : ℝ) {x : ℝ} (hx : 0 < x) :
    ((cover D m q).card : ℝ) ≤
      exp (Fintype.card D * log (1+x) + 2*q*m * log (1+1/x)) := by
  exact RangeTail.cover_bound D m q hx

theorem scales {A ρ : ℝ} (hA : 1 ≤ A) (hρ : 0 < ρ) (K : ℕ) :
    ∃ (δ : ℝ) (q : ℕ → ℝ) (U : ℕ), 0 < U ∧
      K * A + 1 < ρ * ∑ u ∈ Icc 1 U, q u * δ ∧
      ∀ u > 0, Scale A ρ K u δ (q u) := by
  exact RangeTail.scales hA hρ K

theorem gap_large {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k > K, ∀ (x : ℕ) (a : ℝ), 0 ≤ a → gap k a x ≤ δ * x := by
  exact RangeTail.gap_large hδ

theorem targetCover {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {m : ℕ} {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X m π P (fun _ => False))
    (hm : 2 ≤ m) (B : Finset V) (hb : B.card ≤ m) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    prob μ (fun ω => B ⊆ (range m).image (fun i => X i ω)) * x^(m - B.card) ≤
      ((1+x)/2)^(m-2) := by
  exact RangeTail.targetCover h hm B hb x hx hx'

theorem fastestCover {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X (Fintype.card V) π P (fun _ => False))
    (hn : 2 ≤ Fintype.card V) :
    prob μ (fun ω => discovered X (Fintype.card V) ω = Fintype.card V) ≤
      (1/2:ℝ)^(Fintype.card V-2) := by
  exact RangeTail.fastestCover h hn

theorem graphCover {V : Type} [Fintype V] [Nonempty V] (m : ℕ) (hm : 2 ≤ m)
    (hn : Fintype.card V ≤ m) (ν : V → ℝ) (hν : Law ν) (E : V → V → Prop)
    (he : ∀ v w, E v w → E w v) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    prob (wordMass ν (simpleWalk E) (fun _ => False) m) (fun ω =>
      discovered (coord V m) m ω = Fintype.card V) * x^(m - Fintype.card V) ≤
      (Fintype.card V : ℝ)^2 * ((1+x)/2)^(m-2) := by
  exact RangeTail.graphCover m hm hn ν hν E he x hx hx'

theorem cycleCover (n : ℕ) (hn : 3 ≤ n) [NeZero n] :
    let E : ZMod n → ZMod n → Prop := fun v w => w = v + 1 ∨ w = v - 1
    let π : ZMod n → ℝ := fun _ => 1 / (n:ℝ)
    Law π ∧ (∀ v, Law (simpleWalk E v)) ∧ (∀ v w, simpleWalk E v w = simpleWalk E w v) ∧
      prob (wordMass π (simpleWalk E) (fun _ => False) n)
        (fun ω => discovered (coord (ZMod n) n) n ω = n) = (1/2:ℝ)^(n-2) := by
  exact RangeTail.cycleCover n hn

theorem coverStability {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X (Fintype.card V) π P (fun _ => False))
    (hn : 3 ≤ Fintype.card V) :
    (prob μ (fun ω => discovered X (Fintype.card V) ω = Fintype.card V))^2 ≤
      ((1/2:ℝ)^(Fintype.card V-2))^2 *
        ∑ ω, μ ω * (if X 0 ω = X 1 ω then 0 else
          4 * P (X 1 ω) (X 0 ω) * (1 - P (X 1 ω) (X 0 ω))) := by
  exact RangeTail.coverStability h hn

theorem coverRigidity {V Ω : Type} [Fintype V] [Fintype Ω] {μ : Ω → ℝ} {X : ℕ → Ω → V}
    {π : V → ℝ} {P : V → V → ℝ} (h : Walk μ X (Fintype.card V) π P (fun _ => False))
    (hn : 3 ≤ Fintype.card V)
    (he : prob μ (fun ω => discovered X (Fintype.card V) ω = Fintype.card V) =
      (1/2:ℝ)^(Fintype.card V-2)) :
    (∀ v, 0 < π v) ∧ (∀ v w, 0 < P v w → v ≠ w ∧ P v w = 1/2) ∧
    (∀ v w, π v = π w) ∧ ∀ v w, Relation.ReflTransGen (fun v w => 0 < P v w) v w := by
  exact RangeTail.coverRigidity h hn he

end RangeTailChallenge
