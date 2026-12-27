module

public import SeparableParts.Classification

public section

open SeparableParts SeparableParts.Graph

namespace SeparablePartsChallenge

variable {V : Finset ℕ} {A : Adj} {d : ℕ → ℕ} {b c m D l u x y k : ℕ}

theorem realizes_iff (V : Finset ℕ) (d : ℕ → ℕ) :
    (∃ A, Realizes A V d) ↔ ∃ m, (∑ z ∈ V, d z) = 2*m ∧ ∀ z ∈ V, d z ≤ m := by
  exact SeparableParts.realizes_iff V d

theorem one_block_iff (V : Finset ℕ) (d : ℕ → ℕ) :
    (∃ A, Realizes A V d ∧ Nonseparable A V) ↔ Block (seq V d) := by
  exact SeparableParts.one_block_iff V d

theorem connected_exists (h : Degrees (seq V d) m D) :
    (∃ A, Realizes A V d ∧ Connected A V) ↔ V.card ≤ m+1 := by
  exact SeparableParts.connected_exists h

theorem decomposition_counts (ha : Undirected A) (hp : ∀ z ∈ V, 0 < row A V z) :
    Division A V (blocks A V) (components A V) ∧
      ∀ b c, Division A V b c → blocks A V=b ∧ components A V=c := by
  exact SeparableParts.decomposition_counts ha hp

theorem graph_parts (hp : Positive (seq V d)) (b c : ℕ) :
    (∃ A, Realizes A V d ∧ blocks A V=b ∧ components A V=c) ↔
      Parts b c (seq V d) := by
  exact SeparableParts.graph_parts hp b c

theorem graph_extrema (h : Degrees (seq V d) m D) :
    IsLeast {b | Achievable V d b} (leastCount (seq V d) m D) ∧
      IsGreatest {b | Achievable V d b} (mostCount (seq V d) m) := by
  exact SeparableParts.graph_extrema h

theorem graph_interval (h : Degrees (seq V d) m D) (b : ℕ) :
    Achievable V d b ↔
      leastCount (seq V d) m D ≤ b ∧ b ≤ mostCount (seq V d) m := by
  exact SeparableParts.graph_interval h b

theorem connected_extrema (h : Degrees (seq V d) m D) (hm : V.card ≤ m+1) :
    IsLeast {b | ConnectedCount V d b} (leastConnected (seq V d) m D) ∧
      IsGreatest {b | ConnectedCount V d b} (mostConnected (seq V d) m) := by
  exact SeparableParts.connected_extrema h hm

theorem graph_gaps (h : Degrees (seq V d) m D)
    (hl : ConnectedCount V d l) (hu : ConnectedCount V d u)
    (ha : l ≤ b) (hb : b+1 ≤ u) :
    ConnectedCount V d b ∨ ConnectedCount V d (b+1) := by
  exact SeparableParts.graph_gaps h hl hu ha hb

theorem graph_tree (h : Degrees (seq V d) m D) :
    (Achievable V d (V.card-1) ↔ AtRank (seq V d)) ∧
      (ConnectedCount V d (V.card-1) ↔ AtRank (seq V d)) := by
  exact SeparableParts.graph_tree h

theorem graph_near_rank (h : Degrees (seq V d) m D) :
    Achievable V d (V.card-2) ↔ D < m ∧ 2*V.card ≤ (seq V d).sum/(seq V d).gcd+4 := by
  exact SeparableParts.graph_near_rank h

theorem connected_near_rank (h : Degrees (seq V d) m D) :
    ConnectedCount V d (V.card-2) ↔ D < m ∧
      2*V.card ≤ (seq V d).sum/(seq V d).gcd+3 ∧
      (seq V d).sum/(seq V d).gcd ≠ 2*V.card-2 ∧ ¬Blocked (seq V d) := by
  exact SeparableParts.connected_near_rank h

theorem graph_lower (h : Degrees (seq V d) m D) (hb : b+3 ≤ V.card) :
    Achievable V d b ↔ leastCount (seq V d) m D ≤ b ∧ b ≤ m ∧
      (Divides 2 (seq V d) → 2*b ≤ m) := by
  exact SeparableParts.graph_lower h hb

theorem graph_connected (h : Degrees (seq V d) m D) (b : ℕ) :
    ConnectedCount V d b ↔ ConnectedTest (seq V d) m D b := by
  exact SeparableParts.graph_connected h b

theorem graph_hubs (h : Degrees (seq V d) m D)
    (ht : seq V d = x ::ₘ y ::ₘ Multiset.replicate k 2)
    (hx : 2 ≤ x) (hy : x ≤ y) (b : ℕ) :
    ConnectedCount V d b ↔ HubRanges x y k b := by
  exact SeparableParts.graph_hubs h ht hx hy b

theorem graph_alternating (h : Degrees (seq V d) m D)
    (ht : seq V d = (2*k+2) ::ₘ (2*k+2) ::ₘ Multiset.replicate (2*k) 2)
    (b : ℕ) :
    ConnectedCount V d b ↔ b%2=1 ∧ b ≤ 2*k+1 := by
  exact SeparableParts.graph_alternating h ht b

theorem graph_profiles (h : List ℕ) (hs : Sorted h) (hn : 5 ≤ h.sum) :
    Protects h ↔ 2*h.sum ≤ weight h+1 ∨ (h.length=1 ∧ h.sum%2=1) := by
  exact SeparableParts.graph_profiles h hs hn

theorem graph_cap (h : Degrees (seq V d) m D) (hn : 5 ≤ V.card)
    (hm : ∀ z, 3*(seq V d).count z ≤ V.card+1)
    (l b u : ℕ) (hl : ConnectedCount V d l) (hu : ConnectedCount V d u)
    (ha : l ≤ b) (hb : b ≤ u) : ConnectedCount V d b := by
  exact SeparableParts.graph_cap h hn hm l b u hl hu ha hb

theorem partition_reduction (xs : List ℕ) (R : ℕ)
    (hk : 2 ≤ xs.length) (hp : ∀ x ∈ xs, 0 < x) :
    let s := encoding xs R
    s.card = 2*xs.length ∧ s.Nodup ∧
    (∀ x ∈ s, x%2=1) ∧
    (∀ x ∈ s, ∀ y ∈ s, R*x ≤ (R+1)*y ∧ (x ≠ y → x.Coprime y)) ∧
    (∀ b, 1 ≤ b → b+2 ≤ s.card → ConnectedCount s.toFinset id b) ∧
    (Achievable s.toFinset id (s.card-1) ↔ Balanced (xs : Multiset ℕ)) ∧
    (ConnectedCount s.toFinset id (s.card-1) ↔ Balanced (xs : Multiset ℕ)) := by
  exact SeparableParts.partition_reduction xs R hk hp

end SeparablePartsChallenge
