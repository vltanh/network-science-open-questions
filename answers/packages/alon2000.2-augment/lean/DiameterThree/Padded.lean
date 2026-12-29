module

public import DiameterThree.Kernel

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

open Matrix

variable {V : Type} [Fintype V]

def edge (G : SimpleGraph V) : Kernel V :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

def padded (G : SimpleGraph V) (D : ℕ) : Kernel V :=
  edge G + Matrix.diagonal (fun i => ((D-G.degree i : ℕ) : ℝ))

omit [Fintype V] in
lemma edge_good (G : SimpleGraph V) : good (edge G) := by
  intro i j
  simp only [edge, Matrix.of_apply]
  split <;> simp

omit [Fintype V] in
lemma edge_sym (G : SimpleGraph V) : (edge G)ᵀ = edge G := by
  ext i j
  simp [edge, G.adj_comm j i]

omit [Fintype V] in
lemma edge_hit {G : SimpleGraph V} {i j : V} (e : G.Adj i j) : 1 ≤ edge G i j := by
  simp [edge,e]

lemma edge_vec (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    (edge G *ᵥ x) i = ∑ j ∈ G.neighborFinset i, x j := by
  simp [mulVec, dotProduct, edge, SimpleGraph.neighborFinset_eq_filter, sum_filter]

lemma edge_row (G : SimpleGraph V) (i : V) :
    (edge G *ᵥ 1) i = G.degree i := by simp [edge_vec]

lemma padded_entry (G : SimpleGraph V) (D : ℕ) (i j : V) :
    0 ≤ padded G D i j ∧ (padded G D i j = 0 ∨ 1 ≤ padded G D i j) := by
  by_cases e : i = j
  · subst j
    simp only [padded, Matrix.add_apply, edge, Matrix.of_apply, G.loopless.irrefl,
      ↓reduceIte, zero_add, diagonal_apply_eq, Nat.cast_nonneg, true_and]
    by_cases a : D ≤ G.degree i
    · simp [Nat.sub_eq_zero_of_le a]
    · right
      exact_mod_cast (show 1 ≤ D - G.degree i by omega)
  · by_cases f : G.Adj i j <;> simp [padded,edge,e,f]

lemma padded_hit {G : SimpleGraph V} {i j : V} (D : ℕ) (e : G.Adj i j) :
    1 ≤ padded G D i j := by
  simp [padded,edge,e,diagonal_apply_ne _ e.ne]

lemma pad_flat (G : SimpleGraph V) (D : ℕ) (hd : Bounded G D) :
    Flat (padded G D) D := by
  refine ⟨fun i j => (padded_entry G D i j).1, by simp [padded,edge_sym], ?_⟩
  ext i
  simp [padded, add_mulVec, edge_row, mulVec_diagonal, Nat.cast_sub (hd i)]


variable {A : Kernel V} {d : ℝ}

lemma Flat.two (h : Flat A d) (hs : ∀ i j, A i j = 0 ∨ 1 ≤ A i j) (i j : V) :
    d + A i j ^ 2 - A i j ≤ (A*A) i i := by
  have E (k : V) : A k i = A i k := by
    exact congrArg (fun B : Kernel V => B i k) h.sym
  have b := sum_le_sum (s := univ.erase j)
    (f := fun k => A i k) (g := fun k => A i k * A k i) (fun k _ => by
      rw [E]; rcases hs i k with a | a
      · simp [a]
      · nlinarith)
  rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _), h.row_i,
    ← Matrix.mul_apply, E] at b
  linarith

lemma Flat.three (h : Flat A d) (hs : ∀ i j, A i j = 0 ∨ 1 ≤ A i j) (i j : V) :
    (2*d-1) * A i j ≤ (A*(A*A)) i j := by
  have a := h.two hs i j
  have b := h.two hs j i
  have e : A j i = A i j := by exact congrArg (fun B : Kernel V => B i j) h.sym
  rw [e] at b
  have u := sum_le_sum (s := univ.erase j) (f := fun k => A i k * A k i * A i j)
    (g := fun k => A i k * (A*A) k j) (fun k _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (atEdge h.pos h.pos k i j) (h.pos i k))
  rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _),
    ← sum_mul, ← Matrix.mul_apply, ← Matrix.mul_apply, e] at u
  linarith only [u, mul_le_mul_of_nonneg_right a (h.pos i j),
    mul_le_mul_of_nonneg_right b (h.pos i j), mul_nonneg (h.pos i j) (sq_nonneg (A i j-1))]


def Near (A : Kernel V) (i j : V) :=
  i = j ∨ 1 ≤ A i j ∨ 1 ≤ (A*A) i j ∨ 1 ≤ (A*(A*A)) i j

lemma Flat.ballEntry (h : Flat A d) (hs : ∀ i j, A i j = 0 ∨ 1 ≤ A i j) (i j : V) :
    0 ≤ ball A d i j ∧ (Near A i j → 1 ≤ ball A d i j) := by
  have b := h.three hs i j
  have a := h.pos i j
  have c := h.pos.mul h.pos i j
  simp only [ball, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    have z : d ≤ (A*A) i i := by
      have y := h.two hs i i
      rcases hs i i with t|t <;> nlinarith
    constructor
    · linarith
    · intro; linarith
  rw [ite_eq_right he]
  refine ⟨by linarith, ?_⟩
  rintro (e|e|e|e)
  · exact False.elim (he e)
  · linarith
  · linarith
  · rcases hs i j with t|t
    · rw [t]; linarith
    · linarith

structure Model (G : SimpleGraph V) (A : Kernel V) (d : ℝ)  : Prop extends Flat A d where
  hit : ∀ {i j}, G.Adj i j → 1 ≤ A i j
  cover : ∀ i j, 0 ≤ ball A d i j ∧ (Near A i j → 1 ≤ ball A d i j)

lemma padded_model (G : SimpleGraph V) (D : ℕ) (hd : Bounded G D) :
    Model G (padded G D) D :=
  ⟨pad_flat G D hd, fun h => padded_hit D h,
    (pad_flat G D hd).ballEntry (fun i j => (padded_entry G D i j).2)⟩

end DiameterThree
