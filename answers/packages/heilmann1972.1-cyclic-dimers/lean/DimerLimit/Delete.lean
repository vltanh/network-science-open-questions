module

public import DimerLimit.Triangle

public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

theorem insert_pair (m : Matching M) (a : free M u) (c : free M v) :
    Matching (insert {u,v} M) := by
  have h : ∀ f ∈ M, ∀ w ∈ ({u,v} : Finset V), w ∉ f := by
    intro f hf w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact a f hf
    · exact c f hf
  intro e he f hf w we wf
  rcases mem_insert.mp he with rfl|he <;> rcases mem_insert.mp hf with rfl|hf
  · rfl
  · exact (h f hf w we wf).elim
  · exact (h e he w wf we).elim
  · exact m e he f hf w we wf

theorem free_erase (m : Matching M) (he : e ∈ M) (ue : u ∈ e) : free (M.erase e) u := by
  intro f hf h
  obtain ⟨hf1,hf2⟩ := mem_erase.mp hf
  exact hf1 (m f hf2 e he u h ue)

theorem marginal_eq (he : ({u,v} : Finset V) ∈ G) (b : Finset V → ℝ) :
    marginal G b {u,v} = b {u,v} * joint G b u v := by
  let e : Finset V := {u,v}
  have aux : ∀ M ∈ event G (fun M => free M u ∧ free M v), e ∉ M := by
    intro M hm h
    exact (mem_event.mp hm).2.1 e h (by simp [e])
  unfold marginal joint prob
  rw [← mul_div_assoc, mul_sum]
  congr 1
  symm
  apply sum_bij (fun M _ => insert e M)
  · intro M hm
    obtain ⟨⟨a,c⟩,h,k⟩ := mem_event.mp hm
    exact mem_event.mpr ⟨⟨insert_subset he a,insert_pair c h k⟩, mem_insert_self _ _⟩
  · intro M hm N hn h
    have h := congrArg (fun t : Edges V => t.erase e) h
    simpa only [erase_insert (aux M hm), erase_insert (aux N hn)] using h
  · intro M hm
    obtain ⟨⟨a,c⟩,d⟩ := mem_event.mp hm
    refine ⟨M.erase e, mem_event.mpr ⟨⟨(erase_subset _ _).trans a,
      c.subset (erase_subset _ _)⟩,free_erase c d ?_,free_erase c d ?_⟩,insert_erase d⟩ <;> simp [e]
  · exact fun M hm => (prod_insert (aux M hm)).symm

@[expose] def incident (M : Edges V) (u : V) := M.filter fun e => u ∈ e

theorem incident_subset : incident M u ⊆ M := filter_subset _ _

theorem incident_cases (m : Matching M) (u : V) :
    incident M u = ∅ ∨ ∃ e ∈ M, u ∈ e ∧ incident M u = {e} := by
  by_cases h : (incident M u).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨a,c⟩ := mem_filter.mp he
    refine Or.inr ⟨e,a,c,?_⟩
    ext f
    rw [mem_singleton]
    constructor
    · intro hf
      exact m f (mem_filter.mp hf).1 e a u (mem_filter.mp hf).2 c
    · rintro rfl
      exact he
  · exact Or.inl (not_nonempty_iff_eq_empty.mp h)

omit [DecidableEq V] in
theorem free_subset (f : free M u) (h : N ⊆ M) : free N u :=
  fun e he => f e (h he)

end DimerLimit
