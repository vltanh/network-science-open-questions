module

public import FactorObstructions.Regions

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

variable {I : Type*} [Fintype I] {A B : Finset V} {C : I → Finset V}
  {i : I} {W : Finset V}

namespace Regions

variable (h : G.Regions A B C)
include h

omit [Fintype V] [Fintype E] in
lemma point (v : V) : (if v ∈ A then 1 else 0 : ℕ) + (if v ∈ B then 1 else 0) +
    (∑ i, if v ∈ C i then 1 else 0) = 1 := by
  rcases h.total v with ha|hb|⟨i,hi⟩
  · have hn (i) : v ∉ C i := fun hv => (h.away i _ hv).1 ha
    simp [ha,h.separate _ ha,hn]
  · have hn (i) : v ∉ C i := fun hv => (h.away i _ hv).2 hb
    have ha : v ∉ A := fun hh => h.separate _ hh hb
    simp [ha,hb,hn]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [hi,(h.away i v hi).1,(h.away i v hi).2]
  intro j _ hn
  exact ite_eq_right fun hj => hn (h.parts _ _ _ hj hi)

omit [Fintype E] in
lemma size : A.card + B.card + (∑ i, (C i).card) = Fintype.card V := by
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl fun v _ => h.point v
  rw [sum_add_distrib,sum_add_distrib,sum_comm] at he
  simpa [sum_ite_mem] using he

omit [Fintype E] in
lemma sum (f : V → ℝ) : (∑ v ∈ A, f v) + (∑ v ∈ B, f v) +
    (∑ i, ∑ v ∈ C i, f v) = ∑ v, f v := by
  have aux (M : Finset V) : (∑ v ∈ M, f v) =
      ∑ v, (if v ∈ M then (1 : ℝ) else 0) * f v := by
    simp [ite_mul,sum_ite_mem]
  rw [aux A,aux B]
  simp_rw [fun i => aux (C i)]
  rw [sum_comm,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [← sum_mul,← add_mul]
  have he : (if v ∈ A then (1 : ℝ) else 0) + (if v ∈ B then 1 else 0) +
      (∑ i, if v ∈ C i then 1 else 0) = 1 := by
    exact_mod_cast h.point v
  rw [he,one_mul]

end Regions

end FactorObstructions.Graph
