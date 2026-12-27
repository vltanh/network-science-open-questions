module

public import Tetrix.Tests

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Tetrix


theorem lattice (k : ℕ) (u : Address) (i : Letter) :
    ∃ n : ℕ, offset k u i = n * radius k := by
  induction k with
  | zero => exact ⟨0, by simp [offset]⟩
  | succ k ih =>
    obtain ⟨n, h⟩ := ih
    rw [append, h, half]
    split
    · exact ⟨2*n+1, by push_cast; ring⟩
    · exact ⟨2*n, by push_cast; ring⟩

theorem spacing {k : ℕ} {u v : Address} {i : Letter}
    (h : offset k u i < offset k v i) :
    offset k u i + radius k ≤ offset k v i := by
  obtain ⟨a, e⟩ := lattice k u i
  obtain ⟨b, f⟩ := lattice k v i
  rw [e, f] at h ⊢
  have t : a + 1 ≤ b := Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ (radius_pos k)).mp h)
  have q := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t) (radius_pos k).le
  push_cast at q
  linarith

theorem equal_offsets {k : ℕ} {u v : Address} (e : cell k u = cell k v) :
    offset k u = offset k v := by
  have sub : ∀ i, offset k v i ≤ offset k u i := by
    intro i
    obtain ⟨j, ne⟩ := exists_ne i
    have m := vertex k u j
    rw [e] at m
    simpa [ne] using m.2 i
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => sub i)).mp ((mass k v).trans (mass k u).symm)
  exact funext fun i => (eq i (Finset.mem_univ i)).symm

/-- Two different cells at the same level meet only at corners. See `lem:overlap`. -/
theorem overlap {k : ℕ} {u v : Address} {x : Point} (a : x ∈ cell k u)
    (b : x ∈ cell k v) (ne : cell k u ≠ cell k v) :
    ∃ i : Letter, ∀ j, x j = offset k u j + if i = j then radius k else 0 := by
  have ex : ∃ i, offset k u i < offset k v i := by
    by_contra! no
    have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun i _ => no i)).mp ((mass k v).trans (mass k u).symm)
    have t : offset k v = offset k u := funext fun i => eq i (Finset.mem_univ i)
    exact ne (by unfold cell; rw [t])
  obtain ⟨i, h⟩ := ex
  let z := fun j => offset k u j + if i = j then radius k else 0
  have t : ∀ j, z j ≤ x j := by
    intro j
    dsimp [z]
    split
    · subst j
      exact (spacing h).trans (b.2 _)
    · simpa using a.2 j
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => t i)).mp ((vertex k u i).1.trans a.1.symm)
  exact ⟨i, fun j => (eq j (Finset.mem_univ j)).symm⟩

abbrev Pair := {p : Letter × Letter // p.1 ≤ p.2}

theorem card_pair : Fintype.card Pair = 10 := by decide

def joint (k : ℕ) (u : Address) (i j : Letter) : Point :=
  fun l => offset k u l + (if i = l then radius (k+1) else 0) +
    if j = l then radius (k+1) else 0

def marks (k : ℕ) (u : Address) := range fun p : Pair => joint k u p.val.1 p.val.2

theorem marked (k : ℕ) (u : Address) (i j : Letter) : joint k u i j ∈ marks k u := by
  rcases le_total i j with l | l
  · exact ⟨⟨(i,j), l⟩, rfl⟩
  · refine ⟨⟨(j,i), l⟩, ?_⟩
    funext z
    simp only [joint]
    ring

theorem unmarked {k : ℕ} {u v : Address} {x : Point} (a : x ∈ cell k u)
    (b : x ∈ cell k v) (m : x ∉ marks k u) : cell k u = cell k v := by
  by_contra ne
  obtain ⟨i, t⟩ := overlap a b ne
  apply m
  have e : x = joint k u i i := by
    funext j
    rw [t, joint, half]
    split <;> ring
  rw [e]
  exact marked _ _ _ _

end Tetrix
