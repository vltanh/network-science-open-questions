module

public import FactorObstructions.Partition

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {I : Type*} [Fintype I] {A B : Finset V} {C : I → Finset V}

omit [Fintype V] [Fintype E] in
lemma side_point (G : Graph V E) (e : E)
    (h : ∀ v : V, (if v ∈ A then 1 else 0 : ℕ) + (if v ∈ B then 1 else 0) +
      (∑ i, if v ∈ C i then 1 else 0) = 1) :
    (if G.crosses A e then 1 else 0 : ℕ) =
    (if G.between A B e then 1 else 0) +
      (∑ i, if G.between A (C i) e then 1 else 0) := by
  have hz (v) (hv : v ∈ A) : v ∉ B ∧ ∀ i, v ∉ C i := by
    have he := h v
    rw [ite_eq_left hv] at he
    constructor
    · intro hb
      rw [ite_eq_left hb] at he
      omega
    intro i hi
    have hp := single_le_sum (s := univ) (f := fun j => if v ∈ C j then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [ite_eq_left hi] at hp
    omega
  by_cases hl : G.left e ∈ A <;> by_cases hr : G.right e ∈ A
  · simp [crosses,between,hl,hr,(hz _ hl).1,(hz _ hr).1,(hz _ hl).2,(hz _ hr).2]
  · simpa [crosses,between,hl,hr] using (h (G.right e)).symm
  · simpa [crosses,between,hl,hr] using (h (G.left e)).symm
  simp [crosses,between,hl,hr]

omit [Fintype V] [Fintype E] in
lemma filtered_count {M : Finset E} (p : E → Prop) [DecidablePred p] :
    (∑ e ∈ M, if p e then 1 else 0 : ℕ) = (M.filter p).card := by simp [sum_boole]

omit [Fintype V] in
lemma intersection_count (M : Finset E) (p : E → Prop) [DecidablePred p] :
    (M ∩ (univ.filter p)).card = ∑ e ∈ M, if p e then 1 else 0 := by
  have he : M ∩ univ.filter p = M.filter p := by ext; simp
  rw [he,card_filter]

omit [Fintype V] in
lemma sides (G : Graph V E) (M : Finset E)
    (h : ∀ v : V, (if v ∈ A then 1 else 0 : ℕ) + (if v ∈ B then 1 else 0) +
      (∑ i, if v ∈ C i then 1 else 0) = 1) :
    (M ∩ G.cut A).card = (M ∩ G.boundary A B).card +
      ∑ i, (M ∩ G.boundary A (C i)).card := by
  simp only [cut,boundary,intersection_count]
  rw [sum_comm (s := (univ : Finset I)),← sum_add_distrib]
  exact sum_congr rfl fun e _ => side_point G e h

namespace Regions

variable (h : G.Regions A B C)
include h

omit [Fintype V] in
lemma left_count (M : Finset E) :
    (M ∩ G.cut A).card = (M ∩ G.boundary A B).card +
      ∑ i, (M ∩ G.boundary A (C i)).card := sides G M h.point

omit [Fintype V] in
lemma right_count (M : Finset E) :
    (M ∩ G.cut B).card = (M ∩ G.boundary A B).card +
      ∑ i, (M ∩ G.boundary B (C i)).card := by
  rw [boundary_comm]
  exact sides G M fun v => by rw [add_comm (if v ∈ B then _ else _)]; exact h.point v

omit [Fintype V] [Fintype I] [Fintype E] in
lemma region_point (i : I) (e : E) :
    (if G.crosses (C i) e then 1 else 0 : ℕ) =
      (if G.between A (C i) e then 1 else 0) + (if G.between B (C i) e then 1 else 0) := by
  by_cases hl : G.left e ∈ C i <;> by_cases hr : G.right e ∈ C i
  · simp [crosses,between,hl,hr,(h.away i _ hl).1,(h.away i _ hr).1,
      (h.away i _ hl).2,(h.away i _ hr).2]
  · rcases h.total (G.right e) with ha|hb|⟨j,hj⟩
    · simp [crosses,between,hl,hr,ha,h.separate _ ha]
    · have hn : G.right e ∉ A := fun ha => h.separate _ ha hb
      simp [crosses,between,hl,hr,hb,hn]
    exact (hr ((h.closed _ _ _ hl hj).symm ▸ hj)).elim
  · rcases h.total (G.left e) with ha|hb|⟨j,hj⟩
    · simp [crosses,between,hl,hr,ha,h.separate _ ha]
    · have hn : G.left e ∉ A := fun ha => h.separate _ ha hb
      simp [crosses,between,hl,hr,hb,hn]
    exact (hl ((h.closed _ _ _ hj hr) ▸ hj)).elim
  simp [crosses,between,hl,hr]

omit [Fintype V] [Fintype I] in
lemma region_count (M : Finset E) (i : I) :
    (M ∩ G.cut (C i)).card = (M ∩ G.boundary A (C i)).card +
      (M ∩ G.boundary B (C i)).card := by
  simp only [cut,boundary,intersection_count]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ => h.region_point i e

end Regions

end FactorObstructions.Graph
