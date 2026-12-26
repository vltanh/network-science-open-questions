module

public import BalancedNets.Routes

/-! Expose all rows except those at two vertices. Only the earlier one can speed up
arrival at the other. The residual constraints are nested in opposite orders. -/

@[expose] public section

namespace BalancedNets

open Finset

variable {V : Type*} [DecidableEq V] {g : Net V} {u v : V} {S T A B : Finset V} {k n : ℕ}

/-- Adding departures from a later vertex cannot hasten an earlier arrival. -/
lemma room_add (h : room g S v n ≤ room g S u n) :
    room (add g v B) S u n = room g S u n := by
  apply le_antisymm
  · by_cases hpos : 0 < room (add g v B) S u n
    · obtain ⟨x, hx, i, r, hi⟩ := room_spec hpos
      rcases r.split_add with r | ⟨a, b, hab, r, _⟩
      · exact room_ge hx r hi
      · exact le_trans (room_ge hx r (by omega)) h
    · omega
  · by_cases hpos : 0 < room g S u n
    · obtain ⟨x, hx, i, r, hi⟩ := room_spec hpos
      exact room_ge hx (r.add v B) hi
    · omega

/-- Install two sets of extra destinations, at `u` and `v` respectively. -/
def join (g : Net V) (u v : V) (A B : Finset V) : Net V :=
  add (add g v B) u A

lemma join_swap (g : Net V) (u v : V) (A B : Finset V) :
    join g u v A B = join g v u B A := by
  funext x
  ext y
  simp only [join, mem_add]
  rw [or_assoc, or_assoc]
  exact or_congr Iff.rfl or_comm

variable [Fintype V]

/-- A new hit uses exactly one departure from `u` after erasing excursions back to `u`. -/
lemma hit_add :
    Hit (add g u A) S T n ↔ Hit g S T n ∨ ¬ A ⊆ safe g T (room g S u n) := by
  rw [not_safe]
  constructor
  · rintro ⟨x, hx, y, hy, r⟩
    rcases r.split_add with r | ⟨i, j, hij, r, z, hz, r'⟩
    · exact .inl ⟨x, hx, y, hy, r⟩
    · exact .inr ⟨z, hz, y, hy, j, room_ge hx r (by omega), r'⟩
  · rintro (⟨x, hx, y, hy, r⟩ | ⟨z, hz, y, hy, j, hj, r⟩)
    · exact ⟨x, hx, y, hy, r.add u A⟩
    · obtain ⟨x, hx, i, r', hi⟩ := room_spec (show 0 < room g S u n by omega)
      exact ⟨x, hx, y, hy, r'.use hz r (by omega)⟩

/-- The first row can reach `v` with `i` steps to spare only if it leaves the
safe set for the time budget `k - i`. -/
lemma safe_add :
    A ⊆ safe (add g v B) T k ↔
      A ⊆ safe g T k ∧ ∀ i ≤ k, A ⊆ safe g {v} (k - i) ∨ B ⊆ safe g T i := by
  constructor
  · intro h
    constructor
    · by_contra hn
      obtain ⟨x, hx, y, hy, j, hj, r⟩ := not_safe.mp hn
      exact mem_safe.mp (h hx) ⟨y, hy, j, hj, r.add v B⟩
    · intro i hi
      by_cases ha : A ⊆ safe g {v} (k - i)
      · exact .inl ha
      right
      by_contra hb
      obtain ⟨x, hx, v', hv', j, hj, r⟩ := not_safe.mp ha
      obtain ⟨z, hz, y, hy, m, hm, r'⟩ := not_safe.mp hb
      obtain rfl := mem_singleton.mp hv'
      exact mem_safe.mp (h hx)
        ⟨y, hy, j + 1 + m, by omega, r.use hz r' le_rfl⟩
  · rintro ⟨ha, hc⟩
    by_contra hn
    obtain ⟨x, hx, y, hy, j, hj, r⟩ := not_safe.mp hn
    rcases r.split_add with r | ⟨a, b, hab, r, z, hz, r'⟩
    · exact mem_safe.mp (ha hx) ⟨y, hy, j, hj, r⟩
    · rcases hc (b + 1) (by omega) with h | h
      · exact mem_safe.mp (h hx) ⟨v, mem_singleton_self _, a, by omega, r⟩
      · exact mem_safe.mp (h hz) ⟨y, hy, b, by omega, r'⟩

/-- Failure constraints for two rows, indexed by the time remaining at the later vertex. -/
def Block (g : Net V) (v : V) (T : Finset V) (k l : ℕ) (A B : Finset V) : Prop :=
  A ⊆ safe g T k ∧ B ⊆ safe g T l ∧
    ∀ i ≤ k, A ⊆ safe g {v} (k - i) ∨ B ⊆ safe g T i

lemma block_iff (hn : ¬Hit g S T n) (h : room g S v n ≤ room g S u n) :
    ¬Hit (join g u v A B) S T n ↔
      Block g v T (room g S u n) (room g S v n) A B := by
  unfold join Block
  rw [hit_add, room_add h, hit_add]
  simp only [hn, false_or, not_or, not_not, safe_add]
  exact and_left_comm

/-- When `v` is itself a target and `u` a seed, the row at `v` is immaterial. -/
lemma target_iff (hu : u ∈ S) (hv : v ∈ T) (hn : ¬Hit g S T n) :
    ¬Hit (join g u v A B) S T n ↔ A ⊆ safe g T n := by
  classical
  have hroom : room g S u n = n := by
    apply le_antisymm
    · unfold room
      exact Nat.findGreatest_le _
    · exact room_ge hu (.stop _ 0) (by omega)
  have hle : room g S v n ≤ room g S u n := by
    rw [hroom]
    unfold room
    exact Nat.findGreatest_le _
  have hv0 : room g S v n = 0 := by
    by_contra h
    obtain ⟨x, hx, a, r, ha⟩ := room_spec
      (show 0 < room g S v n from Nat.pos_of_ne_zero h)
    exact hn ⟨x, hx, v, hv, r.later (by omega)⟩
  rw [block_iff hn hle, hroom, hv0]
  refine ⟨fun h => h.1, fun ha => ⟨ha, ?_, ?_⟩⟩
  · intro x _
    rw [mem_safe]
    rintro ⟨y, _, j, hj, _⟩
    omega
  · intro i hi
    left
    intro x hx
    rw [mem_safe]
    rintro ⟨w, hw, j, hj, r⟩
    obtain rfl := mem_singleton.mp hw
    exact mem_safe.mp (ha hx) ⟨_, hv, j, by omega, r⟩

end BalancedNets
