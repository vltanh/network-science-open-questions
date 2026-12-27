module

public import TreeCounts.EdmondsCut

@[expose] public section

open Finset
open scoped Classical

namespace TreeCounts.Graph.Slots

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x : E → ℝ}
  {b : V → ℕ} {e : E} {v : V}

variable {Y : Finset (Nodes b E)}

lemma odd_pair (h : G.Demands x b) (ht : together Y)
    (hu : region Y = ∅ ∨ region Y = univ) (ho : Odd Y.card) :
    ∃ e, ¬(port e false ∈ Y ↔ port e true ∈ Y) := by
  by_contra! hn
  have hs : Even (∑ s : Place b, if slot s ∈ Y then 1 else (0 : ℕ)) := by
    rcases hu with he|he
    · simp [← in_region ht,he]
    simpa [← in_region ht,he,Fintype.card_sigma,Place] using h.parity
  have he : Even (∑ a : E × Bool, if Sum.inr a ∈ Y then 1 else (0 : ℕ)) := by
    rw [Fintype.sum_prod_type]
    refine ⟨∑ e : E, if port e true ∈ Y then 1 else (0:ℕ),?_⟩
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    change (∑ i, if port e i ∈ Y then 1 else (0:ℕ)) = _
    simp only [Fintype.sum_bool,hn e]
  have hc : Y.card = ∑ a, if a ∈ Y then 1 else (0:ℕ) := by simp [sum_ite_mem]
  rw [hc,Fintype.sum_sum_type] at ho
  exact Nat.not_even_iff_odd.mpr ho (hs.add he)

lemma toll_lower (h : G.Demands x b) (ht : together Y) (he : e ∈ G.cut (region Y)) :
    min (x e) (1-x e) ≤ toll G x Y e := by
  have hc := mem_cut.mp he
  unfold crosses at hc
  by_cases hs : port e false ∈ Y ↔ port e true ∈ Y
  · simp only [toll,Fintype.sum_bool,wire_value h ht,owner,↓reduceIte,Bool.false_eq_true,hs]
    by_cases hv : G.left e ∈ region Y <;> by_cases hp : port e true ∈ Y <;>
      simp [hv] at hc <;> simp [hv,hp,hc]
  unfold toll
  rw [ite_eq_right hs]
  exact (min_le_right _ _).trans (le_add_of_nonneg_right (sum_nonneg fun i _ => wire_nn h _ e i))

lemma unsplit_cut (h : G.Demands x b) (ht : together Y) (ho : Odd Y.card) :
    1 ≤ ∑ a ∈ (lift G b).cut Y, mass G x b a := by
  rw [cut_value]
  by_cases hu : region Y = ∅ ∨ region Y = univ
  · obtain ⟨e,he⟩ := odd_pair h ht hu ho
    have hw : toll G x Y e = 1 := by
      rw [toll,ite_eq_right he,Fintype.sum_bool,wire_value h ht,wire_value h ht]
      rcases hu with hu|hu <;> by_cases hs : port e true ∈ Y <;>
        simp [hs] at he <;> simp [hu,hs,he]
    rw [← hw]
    exact single_le_sum (f := toll G x Y) (fun e _ => toll_nn h _ e) (mem_univ _)
  have hl : (region Y).Nonempty := ne_empty_iff_nonempty.mp (fun he => hu (Or.inl he))
  have hr : (region Y)ᶜ.Nonempty := ne_empty_iff_nonempty.mp fun he =>
    hu (.inr (by rw [← compl_compl (region Y),he,compl_empty]))
  apply (h.cuts _ hl hr).trans
  apply (sum_le_sum (s := G.cut (region Y)) fun _ he => toll_lower h ht he).trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => toll_nn h _ _)

theorem fractional (h : G.Demands x b) :
    (lift G b).Fractional (mass G x b) := by
  refine ⟨?_, fun a _ => simple _ _ a,mass_sum h,?_⟩
  · rintro (e|⟨⟨e,i⟩,s⟩)
    · exact sub_nonneg.mpr (h.bounded e)
    exact arc_nn h _ _ _
  intro Y hy
  by_cases ht : together Y
  · exact unsplit_cut h ht hy
  exact split_cut h ht

end TreeCounts.Graph.Slots
