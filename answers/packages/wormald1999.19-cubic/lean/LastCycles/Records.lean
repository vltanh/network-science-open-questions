module

public import LastCycles.BinSum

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

abbrev Timetable (r l y : ℕ) := Slot r l → Fin (y+1)

def row (a : Timetable r l y) (i : Fin r) : Bins l y := fun j => a (i,j)

def initialCost (d n : ℕ) (a : Timetable r l y) :=
  ∏ i, binCost d (r*l) n (row a i)

lemma initial_nonneg (d n : ℕ) (a : Timetable r l y) :
    0 ≤ initialCost d n a := prod_nonneg fun _ _ => binCost_nonneg _ _ _ _

lemma initial_identity (d : ℕ) (f : Layout V r l) (a : Timetable r l y) :
    (Fintype.card V:ℝ)^(r*l) * potential d f a emptyGraph (blank V y) 0 =
      initialCost d (Fintype.card V) a := by
  have hh : (Fintype.card V:ℝ)^(r*l) =
      ∏ _u : Slot r l, (Fintype.card V:ℝ) := by simp [Slot]
  rw [hh,potential,mul_comm (reserveProduct _ _ _ _ _),← mul_assoc,edges,
    reserveProduct,← prod_mul_distrib,← prod_mul_distrib,Fintype.prod_prod_type]
  have h₀ (u) : externalN f emptyGraph u = ∅ := by
    ext v
    simp [externalN,emptyGraph]
  simp [initialCost,binCost,term,vertex,edge,left,margin,h₀,emptyGraph,cutoffAt,high,row,prv]

lemma layout_bound (V : Type) [Fintype V] (r l : ℕ) :
    Fintype.card (Layout V r l) ≤ Fintype.card V ^ (r*l) := by
  let e : Layout V r l → (Slot r l → V) := fun f => f
  have hi : Function.Injective e := fun _ _ he => Function.Embedding.ext (congrFun he)
  simpa [Slot] using Fintype.card_le_of_injective e hi

def scheduledTotal (a : Timetable r l y) (G : Graph V) (T : Stamps V y) :=
  ∑ f : Layout V r l, scheduled f a G T

lemma traced_record (V : Type) [Fintype V] (hd : 1 ≤ d) (hl : 3 ≤ l)
    (hI : 100*d^2 ≤ I) (ht : t+I = d * Fintype.card V / 2)
    (a : Timetable r l y) :
    traced d I (scheduledTotal a) t (emptyGraph : Graph V) (blank V y) 0 ≤
      exp (loss d (r*l))^(r*l) * initialCost d (Fintype.card V) a := by
  have s := starting_stage V hd hI ht
  let R := exp (loss d (r*l))^(r*l)
  let b (f : Layout V r l) := R * potential d f a emptyGraph (blank V y) 0
  have h (f : Layout V r l) (_ : f ∈ univ) :
      traced d I (scheduled f a) t emptyGraph (blank V y) 0 ≤ b f := by
    exact (trace_envelope s hI (marked_empty V _) le_rfl hl f a).trans
      (mul_le_mul_of_nonneg_right (expense_upper _ _ _) (potential_nonneg _ _ _ _ _ _))
  unfold scheduledTotal
  rw [traced_sum _ _ _ univ (fun f => scheduled f a)]
  refine (sum_le_sum h).trans ?_
  have hm : (0:ℝ) < (Fintype.card V:ℝ)^(r*l) := by
    obtain ⟨p,_⟩ := s.live
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨p.1⟩
    positivity
  apply le_of_mul_le_mul_left _ hm
  rw [mul_sum]
  have hh (f : Layout V r l) (_ : f ∈ univ) :
      (Fintype.card V:ℝ)^(r*l)*b f = R * initialCost d (Fintype.card V) a := by
    unfold b
    rw [mul_left_comm,initial_identity]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast layout_bound V r l)
    (mul_nonneg (by unfold R; positivity) (initial_nonneg _ _ _))

def stamp (f : Layout V r l) (T : Stamps V y) : Timetable r l y :=
  fun u => T (f u) (f (nxt u))

lemma scheduled_iff (a : Timetable r l y) (f : Layout V r l)
    (G : Graph V) (T : Stamps V y) :
    scheduled f a G T = if f ∈ packs r l G ∧ stamp f T = a then 1 else 0 := by
  simp only [scheduled,fits_iff,stamp,funext_iff]

lemma recorded_packs (r l : ℕ) (G : Graph V) (T : Stamps V y) :
    (#(packs r l G):ℝ) = ∑ a : Timetable r l y, scheduledTotal a G T := by
  simp only [scheduledTotal,scheduled_iff,ite_and]
  rw [sum_comm]
  simp

end LastCycles
