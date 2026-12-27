module

public import SeparableParts.Deletion
public import SeparableParts.Gaps

@[expose] public section

open Finset
open scoped Classical

namespace SeparableParts

open Graph


def Realizes (A : Adj) (V : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  Undirected A ∧ ∀ z ∈ V, row A V z = d z

def Achievable (V : Finset ℕ) (d : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ A, Realizes A V d ∧ blocks A V = b

def ConnectedCount (V : Finset ℕ) (d : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ A, Realizes A V d ∧ Connected A V ∧ blocks A V = b

variable {V : Finset ℕ} {A : Adj} {d : ℕ → ℕ} {b c m D l u : ℕ}

theorem Realizes.positive (h : Realizes A V d) (hp : Positive (seq V d)) :
    ∀ z ∈ V, 0 < row A V z := by
  intro z hz
  rw [h.2 z hz]
  exact hp _ (mem_seq.mpr ⟨z,hz,rfl⟩)

theorem decomposition_counts (ha : Undirected A) (hp : ∀ z ∈ V, 0 < row A V z) :
    Division A V (blocks A V) (components A V) ∧
      ∀ b c, Division A V b c → blocks A V=b ∧ components A V=c := by
  exact ⟨(division_iff ha hp _ _).mpr ⟨rfl,rfl⟩,fun _ _ h => h.unique ha⟩

theorem graph_parts (hp : Positive (seq V d)) (b c : ℕ) :
    (∃ A, Realizes A V d ∧ blocks A V=b ∧ components A V=c) ↔
      Parts b c (seq V d) := by
  rw [← counts_iff]
  constructor
  · rintro ⟨A,h,hh⟩
    exact ⟨A,h.1,(division_iff h.1 (h.positive hp) _ _).mpr hh,h.2⟩
  rintro ⟨A,ha,h,hd⟩
  exact ⟨A,⟨ha,hd⟩,h.unique ha⟩

theorem graph_iff (h : Degrees (seq V d) m D) (b : ℕ) :
    Achievable V d b ↔ Attains (seq V d) b := by
  constructor
  · rintro ⟨A,ha,hb⟩
    exact ⟨_,(graph_parts h.positive _ _).mp ⟨A,ha,hb,rfl⟩⟩
  rintro ⟨c,hc⟩
  obtain ⟨A,ha,hb,_⟩ := (graph_parts h.positive _ _).mpr hc
  exact ⟨A,ha,hb⟩

theorem graph_connected_iff (h : Degrees (seq V d) m D) (b : ℕ) :
    ConnectedCount V d b ↔ Parts b 1 (seq V d) := by
  have hn := h.order
  rw [seq_card] at hn
  have hv := card_pos.mp (show 0 < V.card by omega)
  rw [← graph_parts h.positive]
  constructor
  · rintro ⟨A,ha,hc,hb⟩
    exact ⟨A,ha,hb,(connected_iff_one ha.1 (ha.positive h.positive) hv).mp hc⟩
  rintro ⟨A,ha,hb,hc⟩
  exact ⟨A,ha,(connected_iff_one ha.1 (ha.positive h.positive) hv).mpr hc,hb⟩

theorem graph_extrema (h : Degrees (seq V d) m D) :
    IsLeast {b | Achievable V d b} (leastCount (seq V d) m D) ∧
      IsGreatest {b | Achievable V d b} (mostCount (seq V d) m) := by
  have he : Achievable V d = Attains (seq V d) :=
    funext fun b => propext (graph_iff h b)
  rw [he]
  exact ⟨least_count h,most_count h⟩

theorem graph_interval (h : Degrees (seq V d) m D) (b : ℕ) :
    Achievable V d b ↔
      leastCount (seq V d) m D ≤ b ∧ b ≤ mostCount (seq V d) m := by
  rw [graph_iff h,counts_interval h]

theorem connected_extrema (h : Degrees (seq V d) m D) (hm : V.card ≤ m+1) :
    IsLeast {b | ConnectedCount V d b} (leastConnected (seq V d) m D) ∧
      IsGreatest {b | ConnectedCount V d b} (mostConnected (seq V d) m) := by
  have he : ConnectedCount V d = (fun b => Parts b 1 (seq V d)) :=
    funext fun b => propext (graph_connected_iff h b)
  rw [he]
  have hn : (seq V d).card ≤ m+1 := by rwa [seq_card]
  exact ⟨least_connected h hn,most_connected h hn⟩

theorem graph_connected (h : Degrees (seq V d) m D) (b : ℕ) :
    ConnectedCount V d b ↔ ConnectedTest (seq V d) m D b := by
  rw [graph_connected_iff h,connected_spectrum h]

theorem graph_gaps (h : Degrees (seq V d) m D)
    (hl : ConnectedCount V d l) (hu : ConnectedCount V d u)
    (ha : l ≤ b) (hb : b+1 ≤ u) :
    ConnectedCount V d b ∨ ConnectedCount V d (b+1) := by
  rw [graph_connected_iff h,graph_connected_iff h]
  exact gap_bound h ((graph_connected_iff h _).mp hl)
    ((graph_connected_iff h _).mp hu) ha hb

theorem graph_near_rank (h : Degrees (seq V d) m D) :
    Achievable V d (V.card-2) ↔ D < m ∧ 2*V.card ≤ (seq V d).sum/(seq V d).gcd+4 := by
  rw [graph_iff h]
  simpa using near_rank_iff h

theorem connected_near_rank (h : Degrees (seq V d) m D) :
    ConnectedCount V d (V.card-2) ↔ D < m ∧
      2*V.card ≤ (seq V d).sum/(seq V d).gcd+3 ∧
      (seq V d).sum/(seq V d).gcd ≠ 2*V.card-2 ∧ ¬Blocked (seq V d) := by
  rw [graph_connected_iff h]
  simpa using connected_near_iff h

end SeparableParts
