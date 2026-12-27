module

public import WalkMinima.Core

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

theorem size_two {G : SimpleGraph V} {i j : V} (ne : i ≠ j) (missing : ¬ G.Adj i j) :
    2 ≤ size G i := by
  have sub : ({i, j} : Finset V) ⊆ part G i := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [missing]
  have h := card_le_card sub
  simp [ne] at h
  unfold size
  omega

theorem size_one {G : SimpleGraph V} {i : V} (h : size G i = 1) : part G i = {i} := by
  symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (by simp))
  rw [card_singleton]
  unfold size at h
  omega

theorem same_part {G : SimpleGraph V} (p : Paired G) {i j : V} (h : j ∈ part G i) :
    part G i = part G j := by
  by_cases e : i = j
  · rw [e]
  have a : ({i, j} : Finset V) ⊆ part G i := by simp [insert_subset_iff, h]
  have b : ({i, j} : Finset V) ⊆ part G j := by
    simp [insert_subset_iff, (part_symm G i j).mpr h]
  have c : #({i, j} : Finset V) = 2 := by simp [e]
  unfold Paired size at p
  exact (eq_of_subset_of_card_le a (by rw [c]; exact_mod_cast p i)).symm.trans
    (eq_of_subset_of_card_le b (by rw [c]; exact_mod_cast p j))

@[simp]
theorem mem_ends {G : SimpleGraph V} {i : V} : i ∈ ends G ↔ size G i = 2 := by
  simp [ends]

theorem sum_sizes {G : SimpleGraph V} (p : Paired G) (f : ℤ → ℤ) :
    (∑ z, f (size G z)) =
    ((Fintype.card V : ℤ) - #(ends G)) * f 1 + #(ends G) * f 2 := by
  have dec (z : V) : f (size G z) = f 1 + if size G z = 2 then f 2 - f 1 else 0 := by
    by_cases h : size G z = 2
    · rw [ite_eq_left h, h]; ring
    · have a := p z
      have b := one_le G z
      rw [ite_eq_right h, show size G z = 1 by omega, add_zero]
  simp_rw [dec]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul]
  unfold ends
  ring

theorem count_ends {G : SimpleGraph V} (p : Paired G) (m : ℕ) :
    Budget G m ↔ #(ends G) = 2 * m := by
  have h := sum_sizes p (fun x => x)
  rw [budget_iff]
  unfold total
  omega

theorem construct (S : Finset V) (m : ℕ) (e : #S = 2 * m) :
    ∃ G : SimpleGraph V, Paired G ∧ ends G = S := by
  induction m generalizing S with
  | zero =>
    have h : ∀ i : V, size ⊤ i = 1 := by
      intro i
      have q : part ⊤ i = {i} := by ext; simp [SimpleGraph.top_adj, eq_comm]
      simp [size, q]
    have emp : S = ∅ := card_eq_zero.mp (by omega)
    exact ⟨⊤, fun i => by rw [h]; decide, by ext; simp [h, emp]⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #S by omega)
    have ei := card_erase_of_mem hi
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #(S.erase i) by omega)
    have ej := card_erase_of_mem hj
    obtain ⟨G, p, eq⟩ := ih ((S.erase i).erase j) (by omega)
    obtain ⟨ji, hjs⟩ := mem_erase.mp hj
    have ij := Ne.symm ji
    have u : size G i ≠ 2 := by rw [ne_eq, ← mem_ends, eq]; simp
    have v : size G j ≠ 2 := by rw [ne_eq, ← mem_ends, eq]; simp
    have a := size_one (show size G i = 1 by have := p i; have := one_le G i; omega)
    have b := size_one (show size G j = 1 by have := p j; have := one_le G j; omega)
    let U : SimpleGraph V := {
      Adj := fun x y => G.Adj x y ∧ ¬ (x = i ∧ y = j ∨ x = j ∧ y = i)
      symm := by
        constructor
        rintro x y ⟨xy, h⟩
        exact ⟨xy.symm, fun d => h (d.elim (fun r => Or.inr r.symm) (fun r => Or.inl r.symm))⟩
      loopless := ⟨fun x h => h.1.ne rfl⟩ }
    have row (x z : V) : z ∈ part U x ↔
        z ∈ part G x ∨ (x = i ∧ z = j ∨ x = j ∧ z = i) := by
      simp only [mem_part, U]
      tauto
    have ui : size U i = 2 := by
      have h : part U i = {i, j} := by ext z; rw [row, a]; simp [ij]
      simp [size, h, ij]
    have uj : size U j = 2 := by
      have h : part U j = {j, i} := by ext z; rw [row, b]; simp [ji]
      simp [size, h, ji]
    have other (x : V) (xi : x ≠ i) (xj : x ≠ j) : size U x = size G x := by
      have h : part U x = part G x := by ext; rw [row]; simp [xi, xj]
      rw [size, h]; rfl
    refine ⟨U, ?_, ?_⟩
    · intro x
      by_cases xi : x = i
      · rw [xi, ui]
      by_cases xj : x = j
      · rw [xj, uj]
      rw [other x xi xj]
      exact p x
    · ext x
      by_cases xi : x = i
      · simp [xi, ui, hi]
      by_cases xj : x = j
      · simp [xj, uj, hjs]
      rw [mem_ends, other x xi xj, ← mem_ends, eq]
      simp [xi, xj]

/-- Exactly the even sets can be the endpoints of a matching. See `lem:pairing`. -/
theorem pairing (S : Finset V) (m : ℕ) :
    (∃ G : SimpleGraph V, Budget G m ∧ Paired G ∧ ends G = S) ↔ #S = 2 * m := by
  constructor
  · rintro ⟨G, b, p, rfl⟩
    exact (count_ends p m).mp b
  · intro h
    obtain ⟨G, p, eq⟩ := construct S m h
    exact ⟨G, (count_ends p m).mpr (by rw [eq, h]), p, eq⟩

theorem reference (V : Type) [Fintype V] {m : ℕ} (fit : 2 * m ≤ Fintype.card V) :
    ∃ G : SimpleGraph V, Budget G m ∧ Paired G := by
  obtain ⟨S, _, eq⟩ := exists_subset_card_eq (n := 2 * m) (s := univ (α := V)) (by rw [card_univ]; exact fit)
  obtain ⟨G, b, p, _⟩ := (pairing S m).mpr eq
  exact ⟨G, b, p⟩

end WalkMinima
