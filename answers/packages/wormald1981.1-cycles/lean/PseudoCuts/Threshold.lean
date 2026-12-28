module

public import PseudoCuts.Loops

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ} {r : ℕ}

def lost (d : V → ℕ) (i : V) : Finset (Graph V) :=
  (graphs d).filter fun G ↦ #(boundary G {i}) < d i

theorem row_support (d : V → ℕ) (i : V) :
    #(lost d i) + (∑ j, freq d i j) ≤ d i * #(graphs d) + freq d i i := by
  unfold lost freq
  simp only [card_filter]
  rw [sum_comm, ← sum_add_distrib, show d i * #(graphs d) = ∑ _ ∈ graphs d, d i by simp [mul_comm],
    ← sum_add_distrib]
  refine sum_le_sum fun G hg ↦ ?_
  have p : #(boundary G {i}) + (if 0 < G i i then 1 else 0) =
      ∑ j, if 0 < G i j then 1 else 0 := by
    rw [occupied, show (if 0 < G i i then 1 else 0) =
        ∑ j, if j = i then (if 0 < G i j then 1 else 0) else 0 by simp, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by by_cases e : j = i <;> simp [e]
  have h := support_bound G i
  rw [(mem_graphs.mp hg).2] at h
  rw [← p]
  split <;> omega

def budget (R : ℕ) := penalty R * R + (R ^ 3 + 2)

theorem few_lost (hd : ∀ i, 3 ≤ d i ∧ d i ≤ R) (i : V) :
    Fintype.card V * #(lost d i) ≤ budget R * #(graphs d) := by
  have h := sum_lower univ (f := d) fun i _ ↦ (hd i).1
  rw [card_univ] at h
  have n : Fintype.card V ≤ total d := by unfold total; omega
  have q := frequency_rows (fun x ↦ (hd x).2) (i := i) (by have := (hd i).1; omega)
  have a := q.1.trans (Nat.mul_le_mul_right _ (hd i).2)
  have hs : total d * freq d i i ≤ (R ^ 3 + 2) * #(graphs d) := switch (fun x ↦ (hd x).2) i i
  refine (Nat.mul_le_mul_right _ n).trans ?_
  unfold budget
  nlinarith only [Nat.mul_le_mul_left (total d) (row_support d i), q.2, hs,
    Nat.mul_le_mul_left (penalty R) a]

theorem sparse_failure (h : G ∈ fails d r) (hr : 3 ≤ r)
    (hd : ∀ i, r ≤ d i ∧ d i ≤ R) (hn : 2 ≤ Fintype.card V)
    (sp : SparseCuts G R) : G ∈ (low d r).biUnion (lost d) := by
  obtain ⟨hm, bad⟩ := mem_filter.mp h
  obtain ⟨v, he⟩ := mem_graphs.mp hm
  have p := predict (k := 0) (R := R) v
    (fun i ↦ by rw [he]; exact hr.trans (hd i).1)
    (fun i ↦ by rw [he]; exact (hd i).2) (by simp [hn]) sp
  obtain ⟨i, hi⟩ := not_forall.mp (mt (p.1 r).mpr bad)
  have hi_of_hi : #(boundary G {i}) ≤ R := by have := hd i; omega
  have a := sp {i} (by simpa using hn) (hi_of_hi : #(boundary G {i}) ≤ R)
  have b := (boundary_bounds v {i}).1
  have c := (hd i).1
  rw [he, sum_singleton, card_singleton] at a
  exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, mem_filter.mpr ⟨hm, by omega⟩⟩

/-- Low degrees control the vertex connectivity error in both directions.
See `thm:low`. -/
theorem lowThreshold (R : ℕ) :
    ∃ C N : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ) (r : ℕ), 3 ≤ r →
      (∀ i, r ≤ d i ∧ d i ≤ R) → N ≤ Fintype.card V →
      let L := #(univ.filter fun i ↦ d i ≤ r + 1)
      let B := #((graphs d).filter fun G ↦ ¬Vertex G r)
      L * #(graphs d) ≤ (R + 1) * Fintype.card V * B ∧
      Fintype.card V * B ≤ C * (1 + L) * #(graphs d) := by
  obtain ⟨J, c, hc⟩ := few_narrow R (R * R)
  obtain ⟨b, hb⟩ := few_crowded R (J + R)
  refine ⟨b + c + budget R, J + R + 2, ?_⟩
  intro V _ d r hr hd hn
  have hp : 2 ≤ Fintype.card V := by omega
  refine ⟨low_lower hp hr (fun i ↦ (hd i).2), ?_⟩
  change Fintype.card V * #(fails d r) ≤
    (b + c + budget R) * (1 + #(low d r)) * #(graphs d)
  have hd' : ∀ i, 3 ≤ d i ∧ d i ≤ R := fun i ↦ ⟨hr.trans (hd i).1, (hd i).2⟩
  have p : 0 < Fintype.card V := by omega
  have sub : fails d r ⊆ crowded d (J + R) ∪ narrow d J (R * R) ∪ (low d r).biUnion (lost d) := by
    intro G hg
    rw [mem_union]
    by_cases a : G ∈ crowded d (J + R) ∪ narrow d J (R * R)
    · exact .inl a
    rw [mem_union, not_or] at a
    exact .inr (sparse_failure hg hr hd hp
      (sparse_outside (mem_filter.mp hg).1 (fun i ↦ (hd i).2) p a.1 a.2))
  have covered := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have u := scaled_union (low d r) (lost d) fun i _ ↦ few_lost hd' i
  refine (Nat.mul_le_mul_left _ covered).trans ?_
  rw [mul_add, mul_add (Fintype.card V)]
  refine (Nat.add_le_add (Nat.add_le_add (hb d hd' (by omega)) (hc d hd' p)) u).trans ?_
  nlinarith only [Nat.zero_le (budget R * #(graphs d)),
    Nat.zero_le ((b + c) * #(low d r) * #(graphs d))]

end PseudoCuts
