module

public import FactorObstructions.Graph
public import Mathlib.Combinatorics.SimpleGraph.Tutte

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

def support (G : Graph V E) (x : E → ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, 0 < x e ∧ G.hits u e ∧ G.hits v e
  symm := by
    constructor
    rintro a b ⟨h, e, he, ha, hb⟩
    exact ⟨h.symm, e, he, hb, ha⟩
  loopless := ⟨fun v h => h.1 rfl⟩

variable {I : Type*} [Fintype I] {C : I → Finset V} {U : Finset V}

structure Parts (G : Graph V E) (x : E → ℝ) (U : Finset V) (C : I → Finset V) : Prop where
  odd : ∀ i, Odd (C i).card
  avoids : ∀ i v, v ∈ C i → v ∉ U
  unique : ∀ i j v, v ∈ C i → v ∈ C j → i = j
  closed : ∀ i v u, v ∈ C i → u ∉ U → (G.support x).Adj v u → u ∈ C i

namespace Parts

variable (P : G.Parts x U C)

include P

omit [Fintype V] [Fintype I] in
lemma reaches {i : I} (h : G.Fractional x) (he : 0 < x e) (hc : e ∈ G.cut (C i)) :
    G.left e ∈ C i ∧ G.right e ∈ U ∨ G.right e ∈ C i ∧ G.left e ∈ U := by
  have ha : (G.support x).Adj (G.left e) (G.right e) :=
    ⟨h.clean e he, e, he, .inl rfl, .inr rfl⟩
  have hn := mem_cut.mp hc
  unfold crosses at hn
  by_cases hl : G.left e ∈ C i
  · exact .inl ⟨hl, by
      by_contra hr
      exact hn ⟨fun _ => P.closed _ _ _ hl hr ha, fun _ => hl⟩⟩
  have hr : G.right e ∈ C i := by
    by_contra hh
    exact hn (iff_of_false hl hh)
  exact .inr ⟨hr, by
    by_contra hh
    exact hl (P.closed _ _ _ hr hh ha.symm)⟩

omit [Fintype V] in
lemma per_edge (h : G.Fractional x) (e : E) :
    (∑ i, if e ∈ G.cut (C i) then x e else 0) ≤
      ∑ u ∈ U, if e ∈ G.star u then x e else 0 := by
  have hn : ∀ u ∈ U, 0 ≤ if e ∈ G.star u then x e else 0 :=
    fun _ _ => by split <;> simp [h.nonneg]
  by_cases he : 0 < x e
  · by_cases hx : ∃ i, e ∈ G.cut (C i)
    · obtain ⟨i, hi⟩ := hx
      rw [sum_eq_single i]
      · rw [ite_eq_left hi]
        obtain ⟨u, hu, hm⟩ : ∃ u ∈ U, e ∈ G.star u := by
          rcases P.reaches h he hi with ⟨_,hr⟩|⟨_,hl⟩
          · exact ⟨_, hr, mem_star.mpr (.inr rfl)⟩
          · exact ⟨_, hl, mem_star.mpr (.inl rfl)⟩
        have ht := single_le_sum hn hu
        rwa [ite_eq_left hm] at ht
      · intro j _ hj
        apply ite_eq_right
        intro he'
        rcases P.reaches h he he' with ⟨hl, hr⟩|⟨hr,hl⟩ <;>
          rcases P.reaches h he hi with ⟨hl',hr'⟩|⟨hr',hl'⟩
        · exact hj (P.unique _ _ _ hl hl')
        · exact P.avoids _ _ hl hl'
        · exact P.avoids _ _ hr hr'
        · exact hj (P.unique _ _ _ hr hr')
      simp
    have ht : ∀ i, e ∉ G.cut (C i) := not_exists.mp hx
    simpa [ht] using sum_nonneg hn
  have hh := le_antisymm (le_of_not_gt he) (h.nonneg e)
  simp [hh]

omit [Fintype V] in
lemma shortage (h : G.Fractional x) : Fintype.card I ≤ U.card := by
  have hh := sum_le_sum (s := univ) fun e _ => P.per_edge h e
  rw [sum_comm, sum_comm (s := (univ : Finset E)) (t := U)] at hh
  have hl (i : I) : 1 ≤ ∑ e, if e ∈ G.cut (C i) then x e else 0 := by
    simpa [cut, sum_filter] using h.oddCut _ (P.odd i)
  have hr (v : V) : (∑ e, if e ∈ G.star v then x e else 0) = 1 := by
    simpa [star, sum_filter] using h.degree v
  have h₀ := (sum_le_sum (s := univ) fun i _ => hl i).trans hh
  simp_rw [hr] at h₀
  simpa using h₀

end Parts

end FactorObstructions.Graph
