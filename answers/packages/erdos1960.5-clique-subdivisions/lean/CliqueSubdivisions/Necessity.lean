module

public import CliqueSubdivisions.Core

/-! Necessary inequalities on all the degree tails of a subdivision. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n k L : ℕ}

variable {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin k)}

namespace Model

variable (P : Model H G L)

def used : Finset (Fin n) :=
  univ.filter fun v => (∃ i, v = P.root i) ∨
    ∃ i j, ∃ h : H.Adj i j, Interior (P.path i j h) v

theorem root_used (i : Fin k) : P.root i ∈ P.used :=
  mem_filter.mpr ⟨mem_univ _, Or.inl ⟨i,rfl⟩⟩

theorem step_used {i j} (h : H.Adj i j) (t : ℕ) (ht : t ≤ (P.path i j h).len) :
    (P.path i j h).atStep t ∈ P.used := by
  rcases ht.eq_or_lt with he|hl
  · rw [he, (P.path i j h).finish]
    exact P.root_used _
  rcases Nat.eq_zero_or_pos t with he|hp
  · rw [he, (P.path i j h).start]
    exact P.root_used _
  exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨i,j,h,t,hp,hl,rfl⟩⟩

private theorem initial (i j) (h : H.Adj i j) :
    (P.path i j h).atStep 1 = P.root j ∨
      Interior (P.path i j h) ((P.path i j h).atStep 1) := by
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (P.path i j h).pos) with hl|he
  · exact Or.inr ⟨1,one_pos,hl,rfl⟩
  · exact Or.inl ((congrArg (P.path i j h).atStep he).trans (P.path i j h).finish)

private theorem distinct_initial {i j u} (h : H.Adj i j) (h' : H.Adj i u)
    (he : (P.path i j h).atStep 1 = (P.path i u h').atStep 1) : j = u := by
  rcases P.initial i j h with hj|hj <;> rcases P.initial i u h' with hu|hu
  · exact P.root.injective (hj.symm.trans (he.trans hu))
  · exact (P.clear i u h' _ hu j (he.symm.trans hj)).elim
  · exact (P.clear i j h _ hj u (he.trans hu)).elim
  · rw [he] at hj
    rcases P.separate i j i u h h' _ hj hu with hr|hr
    · exact hr.2
    · exact (h'.ne hr.1).elim

theorem root_degree (i : Fin k) : deg H i ≤ (nbr G P.used (P.root i)).card := by
  let f : Fin k → Fin n :=
    fun j => if h : H.Adj i j then (P.path i j h).atStep 1 else P.root i
  apply card_le_card_of_injOn f
  · intro j hj
    have h := ((nbr_mem H _ i j).mp hj).2
    have h0 := (P.path i j h).adj 0 (P.path i j h).pos
    rw [(P.path i j h).start] at h0
    change f j ∈ nbr _ _ _
    simp only [f, dite_eq_left h]
    exact (nbr_mem _ _ _ _).mpr ⟨P.step_used h _ (P.path i j h).pos,h0⟩
  · intro j hj u hu he
    have h := ((nbr_mem H _ i j).mp hj).2
    have h' := ((nbr_mem H _ i u).mp hu).2
    simp only [f,dite_eq_left h,dite_eq_left h'] at he
    exact P.distinct_initial h h' he

theorem used_thick (hH : ∀ i, 2 ≤ deg H i) : Thick G P.used := by
  intro v hv
  rcases (mem_filter.mp hv).2 with ⟨i,rfl⟩ | ⟨i,j,h,t,hp,hl,rfl⟩
  · exact (hH i).trans (P.root_degree i)
  let p := P.path i j h
  change t < p.len at hl
  have h1 := (p.adj (t-1) (by omega)).symm
  rw [Nat.sub_add_cancel hp] at h1
  apply one_lt_card_iff.mpr
  refine ⟨p.atStep (t-1),p.atStep (t+1), ?_, ?_, ?_⟩
  · exact (nbr_mem _ _ _ _).mpr ⟨P.step_used h _ (show t-1 ≤ p.len by omega),h1⟩
  · exact (nbr_mem _ _ _ _).mpr ⟨P.step_used h _ hl,p.adj t hl⟩
  · intro he
    have ht := p.inj (t-1) (t+1) (by omega) hl he
    omega

end Model

/-- The branch images must satisfy every upper-tail inequality. -/
theorem necessary (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) (L : ℕ)
    (hH : ∀ i, 2 ≤ deg H i) (hp : Contains H G L) (d : ℕ) :
    demand H d ≤ supply G d := by
  obtain ⟨P⟩ := hp
  have hu := subset_core (P.used_thick hH)
  apply card_le_card_of_injOn P.root _ P.root.injective.injOn
  intro i hi
  have hi' := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨hu (P.root_used i), hi'.trans
    ((P.root_degree i).trans (card_le_card (nbr_mono le_rfl hu _)))⟩

end

end CliqueSubdivisions
