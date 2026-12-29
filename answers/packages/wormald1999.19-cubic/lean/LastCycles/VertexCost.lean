module

public import LastCycles.Contacts

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {T U : Stamps V y}
  {b c : Graph V → Stamps V y → ℝ}
variable {f : Layout V r l} {u : Slot r l} {a : Slot r l → Fin (y+1)}

def left (a : Slot r l → Fin (y+1)) (x : ℝ) (u : Slot r l) :=
  max ((cutoffAt a u : ℝ)-x) 0

def vertex (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (x : ℝ) (u : Slot r l) :=
  poisson (margin d f G u) (left a x u)

def decrement (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (x : ℝ) (u : Slot r l) :=
  vertex d f a G x u - poisson (margin d f G u - 1) (left a x u)

def reserveProduct (d : ℕ) (f : Layout V r l)
    (a : Slot r l → Fin (y+1)) (G : Graph V) (x : ℝ) :=
  ∏ u, vertex d f a G x u

lemma vertex_nonneg (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (x : ℝ) (u : Slot r l) : 0 ≤ vertex d f a G x u :=
  poisson_nonneg _ (le_max_right _ _)

lemma vertex_link (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (v w : V) (x : ℝ) (u : Slot r l) :
    vertex d f a (link G v w) x u ≤ vertex d f a G x u :=
  poisson_order (margin_link _ _ _ _ _ _) (le_max_right _ _)

lemma reserve_nonneg (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (x : ℝ) : 0 ≤ reserveProduct d f a G x :=
  prod_nonneg (fun _ _ => vertex_nonneg _ _ _ _ _ _)

lemma reserve_link (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (v w : V) (x : ℝ) :
    reserveProduct d f a (link G v w) x ≤ reserveProduct d f a G x :=
  product_real univ (fun _ => vertex_nonneg _ _ _ _ _ _)
    (fun _ => vertex_link _ _ _ _ _ _ _ _)

lemma decrement_bounds (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (x : ℝ) (u : Slot r l) :
    0 ≤ decrement d f a G x u ∧ decrement d f a G x u ≤ vertex d f a G x u :=
  ⟨sub_nonneg.mpr (poisson_mono _ (le_max_right _ _)),
    sub_le_self _ (poisson_nonneg _ (le_max_right _ _))⟩

def saving (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (x : ℝ) (u : Slot r l) :=
  decrement d f a G x u * ∏ z ∈ univ.erase u, vertex d f a G x z

lemma reserve_meet (hs : Simple G) (hp : (v,w) ∈ options d univ G)
    (a : Slot r l → Fin (y+1)) (x : ℝ) (h : meets f u (v,w)) :
    reserveProduct d f a (link G v w) x ≤ reserveProduct d f a G x - saving d f a G x u := by
  unfold reserveProduct saving decrement
  rw [← mul_prod_erase univ _ (mem_univ u),← mul_prod_erase univ (vertex d f a G x) (mem_univ u)]
  rw [← sub_mul,sub_sub_cancel]
  exact mul_le_mul (poisson_order (margin_strict hs hp h) (le_max_right _ _))
    (product_real _ (fun _ => vertex_nonneg _ _ _ _ _ _) (fun _ => vertex_link _ _ _ _ _ _ _ _))
    (prod_nonneg (fun _ _ => vertex_nonneg _ _ _ _ _ _)) (poisson_nonneg _ (le_max_right _ _))

lemma reserve_transition (s : Stage d i G) (hp : (v,w) ∈ options d univ G)
    (f : Layout V r l) (a : Slot r l → Fin (y+1)) (x : ℝ) :
    reserveProduct d f a (link G v w) x ≤ reserveProduct d f a G x -
      ∑ u, if meets f u (v,w) then saving d f a G x u else 0 := by
  by_cases h : ∃ u, meets f u (v,w)
  · obtain ⟨u,h⟩ := h
    rw [sum_eq_single_of_mem u (mem_univ _),ite_eq_left h]
    · exact reserve_meet s.valid.simple hp _ _ h
    intro z _ hne
    exact ite_eq_right (fun hz => hne (unique_meet hz h))
  push Not at h
  simp only [h,ite_false,sum_const_zero,sub_zero]
  exact reserve_link _ _ _ _ _ _ _

def adjusted (d : ℕ) (f : Layout V r l) (a : Slot r l → Fin (y+1))
    (G : Graph V) (x : ℝ) (u : Slot r l) :=
  vertex d f a G x u - contactRate d f G u * decrement d f a G x u

lemma adjusted_bounds (s : Stage d i G) (f : Layout V r l)
    (a : Slot r l → Fin (y+1)) (x : ℝ) (u : Slot r l) :
    0 ≤ adjusted d f a G x u ∧ adjusted d f a G x u ≤ vertex d f a G x u := by
  obtain ⟨hp,hq⟩ := contact_bounds (f:=f) (u:=u) s
  obtain ⟨hd,hv⟩ := decrement_bounds d f a G x u
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hd hq).trans hv),
    sub_le_self _ (mul_nonneg hp hd)⟩

lemma vertex_average (s : Stage d i G) (f : Layout V r l)
    (a : Slot r l → Fin (y+1)) (x : ℝ) :
    (∑ p ∈ options d univ G, reserveProduct d f a (link G p.1 p.2) x)
      / #(options d univ G) ≤ ∏ u, adjusted d f a G x u := by
  have hh (p : V × V) (hp : p ∈ options d univ G) :=
    reserve_transition s (show (p.1,p.2) ∈ options d univ G from hp) f a x
  refine (div_le_div_of_nonneg_right (sum_le_sum hh) s.card_pos.le).trans ?_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ s.card_pos.ne',sum_comm]
  apply le_trans _ (linear_product univ (vertex d f a G x) (adjusted d f a G x)
    (fun _ => vertex_nonneg _ _ _ _ _ _) (fun _ => (adjusted_bounds s _ _ _ _).1)
    (Or.inr fun _ => (adjusted_bounds s _ _ _ _).2))
  rw [reserveProduct,sub_eq_add_neg,div_eq_mul_inv,sum_mul,← sum_neg_distrib]
  refine le_of_eq (congrArg _ (sum_congr rfl ?_))
  intro u _
  rw [← sum_filter,sum_const,nsmul_eq_mul,adjusted,contactRate,contacts,saving]
  ring

end LastCycles
