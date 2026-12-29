module

public import DisjointDensity.Plane

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V K : Type} [Fintype V] [Field K] [Fintype K]

omit [Fintype K] [Fintype V] in
theorem lift_entry (L : V → V → Finset K) (i j : V) (p q : Fiber K) :
    adjacency (simpleLift L) (i,p) (j,q) =
      ∑ c ∈ L i j, adjacency (plane c) p q := by
  classical
  let a := p.2 + q.2 - p.1 * q.1
  by_cases ha : a ∈ L i j
  · rw [sum_eq_single_of_mem a ha]
    · rw [adjacency, ite_eq_left (show simpleLift L (i,p) (j,q) from ha), adjacency, ite_eq_left (show plane a p q from rfl)]
    · intro b _ hb
      exact ite_eq_right (show ¬plane b p q from (Ne.symm hb))
  · rw [adjacency, ite_eq_right (show ¬ simpleLift L (i,p) (j,q) from ha)]
    exact (sum_eq_zero fun b hb => ite_eq_right (show ¬plane b p q from
      fun h => ha ((show a = b from h).symm ▸ hb))).symm

theorem simple_regular (V : Type) [Fintype V] (G : Arc V) (d : ℕ)
    (h : ∀ p, ∑ q, adjacency G p q = (d:ℝ)) : Regular G d := by
  intro p
  have hh : (#(univ.filter (G p)) : ℝ) = ∑ q, adjacency G p q := by
    simp [adjacency]
  exact_mod_cast hh.trans (h p)

/-- Replacing parallel edges by disjoint incidence graphs preserves exact regularity.
See `lem:simplicity`. -/
theorem simplicity (V K : Type) [Fintype V] [Field K] [Fintype K]
    (L : V → V → Finset K) (D : ℕ) (h : regularLabels L D) :
    Simple (simpleLift L) ∧ Regular (simpleLift L) (D * Fintype.card K) := by
  refine ⟨⟨?_, ?_⟩, simple_regular _ _ _ ?_⟩
  · intro p
    simp [simpleLift, h.1]
  · intro p q hq
    unfold simpleLift at *
    rw [h.2.1 q.1 p.1, add_comm q.2.2 p.2.2, mul_comm q.2.1 p.2.1]
    exact hq
  · rintro ⟨i,p⟩
    rw [Fintype.sum_prod_type]
    simp_rw [lift_entry]
    have he (j : V) :
        (∑ q, ∑ c ∈ L i j, adjacency (plane c) p q) = (#(L i j) : ℝ) * Fintype.card K := by
      rw [sum_comm]
      simp [plane_degree]
    simp_rw [he]
    rw [← sum_mul, ← Nat.cast_sum, h.2.2, Nat.cast_mul]

variable {C : Type} [Fintype C]

def slice (f : V × C → ℝ) (i : V) (x : C) := f (i,x)

def piece (H : Kernel (V × C)) (i j : V) : Kernel C := fun p q => H (i,p) (j,q)

def lengths (f : V × C → ℝ) (i : V) : ℝ := length₂ (slice f i)

theorem length_lengths (f : V × C → ℝ) : length₂ (lengths f) = length₂ f := by
  simp only [length₂, lengths, Fintype.sum_prod_type, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    slice]

theorem form_pieces (H : Kernel (V × C)) (f g : V × C → ℝ) :
    form H f g = ∑ i, ∑ j, form (piece H i j) (slice f i) (slice g j) := by
  simp only [form, Fintype.sum_prod_type, piece, slice]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype V] in
private theorem plane_pieces (L : V → V → Finset K) (i j : V) (f g : Fiber K → ℝ) :
    form (piece (adjacency (simpleLift L)) i j) f g -
      form (piece (times (Fintype.card K) (inflate (Fiber K) (multiple L))) i j) f g =
      ∑ c ∈ L i j, (form (adjacency (plane c)) f g -
        form (times (Fintype.card K) (uniform (Fiber K))) f g) := by
  simp only [form, piece, lift_entry, sum_mul, ← sum_sub_distrib]
  rw [sum_comm (s := L i j)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm (s := L i j)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold times uniform inflate multiple
  ring

theorem regular_cauchy (H : Kernel V) (D : ℝ)
    (hp : ∀ i j, 0 ≤ H i j) (hs : ∀ i j, H i j = H j i)
    (hd : ∀ i, ∑ j, H i j = D) (hD : 0 ≤ D) (f g : V → ℝ) :
    |form H f g| ≤ D * length₂ f * length₂ g := by
  let F := fun p : V × V => Real.sqrt (H p.1 p.2) * f p.1
  let G := fun p : V × V => Real.sqrt (H p.1 p.2) * g p.2
  have hF : length₂ F ^ 2 = D * length₂ f ^ 2 := by
    simp only [length₂_sq, Fintype.sum_prod_type, F, mul_pow, Real.sq_sqrt (hp _ _),
      ← sum_mul, hd, mul_sum]
  have hG : length₂ G ^ 2 = D * length₂ g ^ 2 := by
    simp only [length₂_sq, Fintype.sum_prod_type, G, mul_pow, Real.sq_sqrt (hp _ _)]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [← sum_mul]
    rw [sum_congr rfl (fun j _ => hs j i), hd]
  have he : form H f g = ∑ p, F p * G p := by
    rw [form, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp [F, G]
    rw [mul_mul_mul_comm (Real.sqrt _), ← sq, Real.sq_sqrt (hp i j)]
  rw [he]
  apply (inner_cauchy F G).trans
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hD (length₂_nonneg f)) (length₂_nonneg g))
  rw [mul_pow, hF, hG]
  ring_nf
  exact le_rfl

/-- Uniform error for a simultaneous lift of all edge occurrences.
See `thm:fiberError`. -/
theorem fiberError (V K : Type) [Fintype V] [Field K] [Fintype K]
    (L : V → V → Finset K) (D : ℕ) (h : regularLabels L D) :
    Near (adjacency (simpleLift L))
      (times (Fintype.card K) (inflate (Fiber K) (multiple L)))
      (D * Real.sqrt (Fintype.card K)) := by
  intro f g
  have hrow : ∀ i, ∑ j, multiple L i j = (D:ℝ) := fun i => by
    simp [multiple, ← Nat.cast_sum, h.2.2]
  have hsym : ∀ i j, multiple L i j = multiple L j i := fun i j => by
    unfold multiple
    rw [h.2.1]
  have hp : ∀ i j, 0 ≤ multiple L i j := fun _ _ => by unfold multiple; positivity
  have hub := (le_abs_self _).trans (regular_cauchy _ _ hp hsym hrow (by positivity)
      (lengths f) (lengths g))
  rw [length_lengths, length_lengths] at hub
  rw [form_pieces, form_pieces, ← sum_sub_distrib]
  calc
    _ ≤ Real.sqrt (Fintype.card K) * form (multiple L) (lengths f) (lengths g) := by
      conv_rhs => unfold form
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [← sum_sub_distrib, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [plane_pieces]
      apply (abs_sum_le_sum_abs _ _).trans
      refine (sum_le_sum (fun c (_ : c ∈ L i j) => (incidence K c).2
        (slice f i) (slice g j))).trans_eq ?_
      rw [sum_const, nsmul_eq_mul]
      unfold lengths multiple
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hub (Real.sqrt_nonneg _)).trans_eq (by ring)

end DisjointDensity
