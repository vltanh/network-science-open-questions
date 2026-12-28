module

public import PseudoCuts.Regular

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ} {r : ℕ}

def low (d : V → ℕ) (r : ℕ) : Finset V := univ.filter fun i ↦ d i ≤ r + 1

def fails (d : V → ℕ) (r : ℕ) : Finset (Graph V) := (graphs d).filter fun G ↦ ¬Vertex G r

theorem no_low_loop (hn : 2 ≤ Fintype.card V) (hm : G ∈ graphs d)
    (hg : Vertex G r) {i : V} (hl : i ∈ low d r) : G i i = 0 := by
  obtain ⟨hv, he⟩ := mem_graphs.mp hm
  have hd := (mem_filter.mp hl).2
  have p := hg {i} (singleton_nonempty i) (by simpa using hn)
  have q := (boundary_bounds hv {i}).1
  have a := add_volume G {i}
  rw [he, sum_singleton] at a
  simp only [internal, sum_singleton] at a
  obtain ⟨x, hx⟩ := hv.2 i
  omega

omit [Fintype V] in
theorem wedge_le (h : Valid G) {i x y : V} (hx : 0 < G i x) (hy : 0 < G i y) (ne : x ≠ y)
    (hi : y ≠ i) : edge i x + edge i y ≤ G := by
  have a := edge_le h hx
  have e : edge i x i y = 0 := by simp [edge, unitAt, hi, ne.symm]
  have p : 0 < (G - edge i x) i y := by simpa [e] using hy
  exact (add_le_add_right (edge_le (h.sub (valid_edge i x)) p) _).trans_eq
    (add_tsub_cancel_of_le a)

omit [Fintype V] in
theorem off_diagonal {x y : V} (h : x ≠ y) (j : V) : edge x y j j = 0 := by
  by_cases e : j = x
  · simp [edge, unitAt, e, h]
  · simp [edge, unitAt, e]

def marked (d : V → ℕ) (r : ℕ) (G : Graph V) (i : V) : Prop :=
  i ∈ low d r ∧ 0 < G i i ∧ ∀ j ∈ low d r, 0 < G j j → j = i

def records (d : V → ℕ) (r : ℕ) : Finset (Graph V × V × V) :=
  ((fails d r) ×ˢ (univ ×ˢ univ)).filter fun p ↦ 0 < p.1 p.2.1 p.2.2

def restore (q : Graph V × V × V) (i : V) : Graph V :=
  q.1 - (edge i i + edge q.2.1 q.2.2) + (edge i q.2.1 + edge i q.2.2)

theorem mark_exists (hn : 2 ≤ Fintype.card V) (hr : 3 ≤ r) (hm : G ∈ graphs d)
    (hg : Vertex G r) {i : V} (hl : i ∈ low d r) :
    ∃ q ∈ records d r, marked d r q.1 i ∧ restore q i = G := by
  have p := hg {i} (singleton_nonempty i) (by simpa using hn)
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp
    (show 1 < #(boundary G {i}) by omega)
  have a : 0 < G i x := by simpa using (mem_filter.mp hx).2
  have b : 0 < G i y := by simpa using (mem_filter.mp hy).2
  have c : y ≠ i := by simpa using (mem_filter.mp hy).1
  obtain ⟨v, e⟩ := mem_graphs.mp hm
  let L := edge i x + edge i y
  let K := edge i i + edge x y
  have le : L ≤ G := wedge_le v a b ne c
  let H := G - L + K
  have hh : H ∈ graphs d := by
    refine mem_graphs.mpr ⟨(v.sub ((valid_edge i x).add (valid_edge i y))).add
      ((valid_edge i i).add (valid_edge x y)), ?_⟩
    have eq : degree K = degree L := by
      unfold K L
      simp only [degree_add, degree_edge]
      ac_rfl
    unfold H
    rw [degree_add, eq, degree_sub le, tsub_add_cancel_of_le (degree_mono le), e]
  have loop : 0 < H i i := (edge_positive i i).trans_le
    ((Nat.le_add_right _ (edge x y i i)).trans (Nat.le_add_left _ _))
  have bad : H ∈ fails d r := mem_filter.mpr ⟨hh, fun hc ↦
    loop.ne' (no_low_loop hn hh hc hl)⟩
  refine ⟨(H,x,y), mem_filter.mpr ⟨mem_product.mpr ⟨bad, mem_product.mpr ⟨mem_univ _,
    mem_univ _⟩⟩, (edge_positive x y).trans_le ((Nat.le_add_left _ (edge i i x y)).trans
      (Nat.le_add_left _ _))⟩, ⟨hl, loop, ?_⟩, ?_⟩
  · intro j hj he
    by_contra hh'
    have h0 := no_low_loop hn hm hg hj
    have h1 : edge i i j j = 0 := by simp [edge, unitAt, hh']
    simp [H, K, h0, h1, off_diagonal ne j] at he
  · change G - L + K - K + L = G
    rw [add_tsub_cancel_right, tsub_add_cancel_of_le le]

theorem records_bound (d : V → ℕ) (r : ℕ) :
    #(records d r) ≤ #(fails d r) * total d := by
  rw [records, card_filter, sum_product]
  refine sum_upper _ fun H hm ↦ ?_
  have h := (mem_graphs.mp (mem_filter.mp hm).1).2
  rw [sum_product, ← h]
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by dsimp; split <;> omega

theorem low_lower (hn : 2 ≤ Fintype.card V) (hr : 3 ≤ r) (hd : ∀ i, d i ≤ R) :
    #(low d r) * #(graphs d) ≤ (R + 1) * Fintype.card V * #(fails d r) := by
  let S := low d r ×ˢ (graphs d).filter (fun G ↦ Vertex G r)
  have make (p : V × Graph V) (hp : p ∈ S) :
      ∃ q ∈ records d r, marked d r q.1 p.1 ∧ restore q p.1 = p.2 := by
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,e⟩ := mem_filter.mp b
    exact mark_exists hn hr c e a
  let f := fun p : V × Graph V ↦ if h : p ∈ S then (make p h).choose else (0,p.1,p.1)
  have spec (p : V × Graph V) (hp : p ∈ S) :
      f p ∈ records d r ∧ marked d r (f p).1 p.1 ∧ restore (f p) p.1 = p.2 := by
    simpa only [f, dite_eq_left hp] using (make p hp).choose_spec
  have hc : #S ≤ #(records d r) := by
    refine card_le_card_of_injOn f (fun p hp ↦ (spec p hp).1) ?_
    intro p hp q hq e
    obtain ⟨_, ap, bp⟩ := spec p hp
    rw [e] at ap bp
    obtain ⟨_, aq, bq⟩ := spec q hq
    have he := aq.2.2 _ ap.1 ap.2.1
    exact Prod.ext he (by rw [← bp, he, bq])
  have q := hc.trans (records_bound d r)
  unfold S at q
  rw [card_product] at q
  have ht : total d ≤ Fintype.card V * R := by
    simpa [total] using sum_upper univ (f := d) fun i _ ↦ hd i
  have hl := card_le_univ (low d r)
  have hc' : #((graphs d).filter (fun G ↦ Vertex G r)) + #(fails d r) = #(graphs d) :=
    card_filter_add_card_filter_not _
  rw [← hc', mul_add]
  exact (Nat.add_le_add (q.trans (Nat.mul_le_mul_left _ ht))
    (Nat.mul_le_mul_right _ hl)).trans_eq (by ring)

end PseudoCuts
