module

public import PseudoCuts.Switch

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

def total (d : V → ℕ) : ℕ := ∑ i, d i

def coeff (d : V → ℕ) : ℕ := ∏ i, (d i).factorial

def scaled (d : V → ℕ) : ℕ := #(graphs d) * coeff d

theorem total_sub {a : V → ℕ} (h : a ≤ d) : total (d - a) + total a = total d := by
  have : total (d - a + a) = total d := by rw [tsub_add_cancel_of_le h]
  simpa only [total, Pi.add_apply, sum_add_distrib] using this

theorem total_decrement {u v : V} (h : degree (edge u v) ≤ d) :
    total (d - degree (edge u v)) + 2 = total d := by
  simpa only [total, sum_degree_edge] using total_sub h

theorem total_unit (x : V) : total (unitAt x) = 1 := by simp [total, unitAt]

theorem remove_unit {i : V} (hi : 0 < d i) :
    coeff d = d i * coeff (d - unitAt i) := by
  have e : (∏ x ∈ univ.erase i, ((d - unitAt i) x).factorial) =
      ∏ x ∈ univ.erase i, (d x).factorial := by
    refine prod_congr rfl fun j hj ↦ ?_
    simp [unitAt, (mem_erase.mp hj).1]
  unfold coeff
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ
    (fun x ↦ ((d - unitAt i) x).factorial) (mem_univ i), e, ← mul_assoc]
  simp [unitAt, Nat.mul_factorial_pred hi.ne']

theorem step_pos {i j : V} (hi : 0 < d i) :
    degree (edge i j) ≤ d ↔ 0 < (d - unitAt i) j := by
  rw [degree_edge]
  constructor
  · intro h
    have h' := h j
    simp [unitAt] at h' ⊢
    omega
  · intro h x
    by_cases e : x = j
    · subst x
      simp [unitAt] at h ⊢
      omega
    · by_cases p : x = i
      · subst x
        simp [unitAt, e]
        omega
      · simp [unitAt, e, p]

theorem remove_edge {i j : V} (h : degree (edge i j) ≤ d) :
    coeff d = d i * (d - unitAt i) j * coeff (d - degree (edge i j)) := by
  have hi : 0 < d i := by
    have p := h i
    simp [unitAt] at p
    omega
  rw [remove_unit hi, remove_unit ((step_pos hi).mp h), degree_edge, tsub_add_eq_tsub_tsub,
    mul_assoc]

theorem empty_at {i j : V} (h : ¬degree (edge i j) ≤ d) : freq d i j = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ hg hp ↦ h (supported hg hp))

theorem edge_sum {i j : V} (le : degree (edge i j) ≤ d) :
    ∑ G ∈ graphs d, G i j =
      (1 + unitAt i j) * freq d i j + ∑ G ∈ graphs (d - degree (edge i j)), G i j := by
  let r := d - degree (edge i j)
  have e : (graphs d).filter (fun G ↦ 0 < G i j) =
      (graphs r).image (· + edge i j) := by
    ext G
    constructor
    · intro hm
      obtain ⟨h, hp⟩ := mem_filter.mp hm
      obtain ⟨hg, eq⟩ := mem_graphs.mp h
      have hl := edge_le hg hp
      exact mem_image.mpr ⟨G - edge i j, mem_graphs.mpr ⟨hg.sub (valid_edge i j),
        by rw [degree_sub hl, eq]⟩, tsub_add_cancel_of_le hl⟩
    · intro hm
      obtain ⟨H, hh, rfl⟩ := mem_image.mp hm
      obtain ⟨hv, he⟩ := mem_graphs.mp hh
      exact mem_filter.mpr ⟨mem_graphs.mpr ⟨hv.add (valid_edge i j),
        by rw [degree_add, he, show r + degree (edge i j) = d from tsub_add_cancel_of_le le]⟩,
        (edge_positive i j).trans_le (Nat.le_add_left _ _)⟩
  have c : edge i j i j = 1 + unitAt i j := by
    by_cases h : i = j <;> simp [edge, unitAt, h, Ne.symm]
  have q : ∑ G ∈ (graphs d).filter (fun G ↦ 0 < G i j), G i j =
      ∑ G ∈ graphs d, G i j :=
    sum_subset (filter_subset _ _) fun G hg hn ↦
      Nat.eq_zero_of_not_pos fun p ↦ hn (mem_filter.mpr ⟨hg, p⟩)
  rw [← q, e, sum_image (fun _ _ _ _ h ↦ add_right_cancel h), freq_eq le]
  simp [r, sum_add_distrib, c, add_comm, mul_comm]

theorem entry_bound (hd : ∀ i, d i ≤ R) (i j : V) :
    total d * ∑ G ∈ graphs d, G i j ≤
      (total d + R * (R ^ 3 + 4)) * freq d i j + total d * (unitAt i j * freq d i j) := by
  by_cases h : degree (edge i j) ≤ d
  · let r := d - degree (edge i j)
    have hr (x : V) : r x ≤ R := (Nat.sub_le _ _).trans (hd x)
    have q : total d * ∑ G ∈ graphs r, G i j ≤ R * (R ^ 3 + 4) * freq d i j := by
      rw [freq_eq h, ← total_decrement h]
      have hs : total r * freq r i j ≤ (R ^ 3 + 2) * #(graphs r) := switch hr i j
      calc
        _ ≤ (total r + 2) * (R * freq r i j) := Nat.mul_le_mul_left _ (sum_at r i j hr)
        _ = R * (total r * freq r i j + 2 * freq r i j) := by ring
        _ ≤ R * ((R ^ 3 + 2) * #(graphs r) + 2 * #(graphs r)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hs (Nat.mul_le_mul_left _ freq_le))
        _ = _ := by unfold r; ring
    rw [edge_sum h]
    unfold r at q
    nlinarith only [q]
  · have p := sum_at d i j hd
    rw [empty_at h] at p ⊢
    rw [mul_zero, Nat.le_zero] at p
    simp [p]

theorem degree_sum (d : V → ℕ) (i : V) :
    ∑ j, ∑ G ∈ graphs d, G i j = d i * #(graphs d) := by
  rw [sum_comm, show d i * #(graphs d) = ∑ _ ∈ graphs d, d i by simp [mul_comm]]
  exact sum_congr rfl fun G h ↦ congrFun (mem_graphs.mp h).2 i

def penalty (R : ℕ) : ℕ := R * (R ^ 3 + 4) + (R ^ 3 + 2) * R

theorem frequency_rows (hd : ∀ i, d i ≤ R) {i : V} (hi : 0 < d i) :
    (∑ j, freq d i j) ≤ d i * #(graphs d) ∧
    total d * (d i * #(graphs d)) ≤ (total d + penalty R) * ∑ j, freq d i j := by
  rw [← degree_sum]
  constructor
  · refine sum_le_sum fun j _ ↦ ?_
    rw [freq, card_filter]
    exact sum_le_sum fun G _ ↦ by split <;> omega
  have hf : #(graphs d) ≤ R * ∑ j, freq d i j := by
    rw [mul_sum]
    have h1 := sum_le_sum (s := univ) fun j _ ↦ sum_at d i j hd
    rw [degree_sum] at h1
    exact (Nat.le_mul_of_pos_left _ hi).trans h1
  rw [mul_sum]
  refine (sum_le_sum fun j _ ↦ entry_bound hd i j).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have e : (∑ j, unitAt i j * freq d i j) = freq d i i := by
    simp [unitAt, ite_mul]
  rw [e]
  have q : total d * freq d i i ≤ (R ^ 3 + 2) * #(graphs d) := switch hd i i
  unfold penalty
  nlinarith only [q.trans (Nat.mul_le_mul_left (R ^ 3 + 2) hf)]

end PseudoCuts
