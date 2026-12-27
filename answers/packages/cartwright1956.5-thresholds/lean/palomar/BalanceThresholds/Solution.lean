module

public import BalanceThresholds.Bridge

public section
open Finset
open BalanceThresholds BalanceThresholds.Network

namespace BalanceThresholdsChallenge

variable {E X V G : Type} [DecidableEq E] [Fintype E] {keep : X → Finset E}
  {k : ℕ} {S J : Finset E} {C : Finset (Finset E)} {width : Finset E → ℝ}

theorem single_iff_extendible (hk : 1 ≤ k) :
    Single keep k ↔ Extendible keep k := by
  exact BalanceThresholds.single_iff_extendible hk

theorem calibration (w : E → ℝ) (pos : ∀ e, 0 ≤ w e) :
    ∃ (C : Finset (Finset E)) (width : Finset E → ℝ), Nested C ∧
      (∀ S ∈ C, S.Nonempty ∧ S ⊆ support w ∧ 0 < width S) ∧
      (∀ e, strength C width e = w e) ∧
      ((support w).Nonempty → support w ∈ C) := by
  exact BalanceThresholds.calibration w pos

theorem loss_eq (keep : X → Finset E) (C : Finset (Finset E))
    (width : Finset E → ℝ) (x : X) :
    loss keep C width x = ∑ e ∈ univ \ keep x, strength C width e := by
  exact BalanceThresholds.loss_eq keep C width x

variable [Nonempty X]

theorem uniform_bound (hk : 1 ≤ k) (h : Single keep k) (chain : Nested C) :
    ∃ x, (∀ S ∈ C, #(S \ keep x) ≤ k * deficit keep S) ∧
    ∀ w : Finset E → ℝ, (∀ S ∈ C, 0 ≤ w S) →
      loss keep C w x ≤ (k : ℝ) * area keep C w := by
  exact BalanceThresholds.uniform_bound hk h chain

theorem factor_bound (hk : 1 ≤ k) (h : Single keep k) (chain : Nested C)
    (hw : ∀ S ∈ C, 0 ≤ width S) :
    area keep C width ≤ optimum keep C width ∧
    optimum keep C width ≤ (k : ℝ) * area keep C width := by
  exact BalanceThresholds.factor_bound hk h chain hw

theorem factor_iff {k : ℕ} (hk : 1 ≤ k) :
    (∀ (C : Finset (Finset E)) (w : Finset E → ℝ), Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum keep C w ≤ (k : ℝ) * area keep C w) ↔ Single keep k := by
  exact BalanceThresholds.factor_iff hk

theorem cap_bound (keep : X → Finset E) (hw : ∀ T ∈ C, 0 ≤ width T)
    (hs : S ∈ C) (largest : ∀ T ∈ C, T ⊆ S)
    (unit : 1 ≤ width S) {R : ℝ} (hr : 0 ≤ R)
    (cap : ∀ e ∈ S, strength C width e ≤ R) :
    optimum keep C width ≤ R * area keep C width := by
  exact BalanceThresholds.cap_bound keep hw hs largest unit hr cap

theorem sharp (mx : MaxOn keep S J) (ne : J ≠ S) {e : E}
    (hf : Fits keep (S.erase e)) {r : ℝ} (hr : 1 ≤ r) (cap : r ≤ #(S \ J)) :
    Nested {S,J} ∧ (∀ T ∈ ({S,J} : Finset (Finset E)), 0 ≤ surcharge S r T) ∧
    (∀ a, strength {S,J} (surcharge S r) a = if a ∈ J then r else if a ∈ S then 1 else 0) ∧
    area keep {S,J} (surcharge S r) = 1 ∧ optimum keep {S,J} (surcharge S r) = r := by
  exact BalanceThresholds.sharp mx ne hf hr cap

theorem tight_layer (hk : 1 ≤ k) (h : Single keep k) (chain : Nested C)
    (hw : ∀ T ∈ C, 0 ≤ width T) (hs : S ∈ C) (pos : 0 < width S)
    (tight : optimum keep C width = (k : ℝ) * area keep C width) :
    ∃ J, MaxOn keep S J ∧ #(S \ J) = k * deficit keep S := by
  exact BalanceThresholds.tight_layer hk h chain hw hs pos tight

theorem tight_support (hk : 1 ≤ k) (h : Single keep k)
    (mx : MaxOn keep S J) (ne : J ≠ S) (tight : #(S \ J) = k * deficit keep S)
    {r : ℝ} (hr : 1 ≤ r) (cap : r ≤ k) :
    area keep {S,J} (surcharge S r) = deficit keep S ∧
    optimum keep {S,J} (surcharge S r) = r * deficit keep S := by
  exact BalanceThresholds.tight_support hk h mx ne tight hr cap

end BalanceThresholdsChallenge

namespace BalanceThresholdsChallenge

variable {E V G : Type} [DecidableEq E] [Fintype E] {k : ℕ}

section
variable (N : Network V E G) [Group G]

theorem weighted_iff_load (hk : 1 ≤ k) :
    (∀ (C : Finset (Finset E)) (w : Finset E → ℝ), Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum N.satisfied C w ≤ (k : ℝ) * area N.satisfied C w) ↔ N.LoadBound k := by
  exact BalanceThresholds.Network.weighted_iff_load N hk

theorem single_iff_forest {k : ℕ} (hk : 1 ≤ k) :
    Single N.satisfied k ↔ N.ForestBound k := by
  exact BalanceThresholds.Network.single_iff_forest N hk

end

variable (N : Network V E ℤˣ)

theorem weighted_iff_congestion (hk : 1 ≤ k) :
    (∀ (C : Finset (Finset E)) (w : Finset E → ℝ), Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum N.satisfied C w ≤ (k : ℝ) * area N.satisfied C w) ↔ N.CongestionBound k := by
  exact BalanceThresholds.Network.weighted_iff_congestion N hk

theorem all_signings {k : ℕ} (hk : 1 ≤ k) :
    (∀ (s : E → ℤˣ) (C : Finset (Finset E)) (w : Finset E → ℝ),
      Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum (N.resign s).satisfied C w ≤ (k : ℝ) * area (N.resign s).satisfied C w) ↔
    N.BondBound (k+1) := by
  exact BalanceThresholds.Network.all_signings N hk

variable [DecidableEq V] [Fintype V]

theorem exact_iff_cycles :
    (∀ (L : Finset (Finset E)) (w : Finset E → ℝ), Nested L → (∀ S ∈ L, 0 ≤ w S) →
      optimum N.satisfied L w = area N.satisfied L w) ↔
    ∀ A B, N.NegativeCycle A → N.NegativeCycle B → A ≠ B → Disjoint A B := by
  exact BalanceThresholds.Network.exact_iff_cycles N

end BalanceThresholdsChallenge
