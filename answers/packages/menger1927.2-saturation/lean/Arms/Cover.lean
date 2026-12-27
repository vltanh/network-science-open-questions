module

public import Arms.Trace

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

namespace Arms


variable {X : Type} [TopologicalSpace X] {p : X} {o : Prop} {A : Set X}

theorem Simple.add [T2Space X] (h : Simple o p A) {q : X} (hq : q ≠ p) :
    Simple o p (insert q A) := by
  obtain ⟨V, W, v, w, qv, pw, d⟩ := t2_separation hq
  refine h.larger (subset_insert _ _) fun O m => ?_
  obtain ⟨U, a, sub, pre⟩ := h.2.2 (O ∩ W) (Filter.inter_mem m (w.mem_nhds pw))
  refine ⟨U, a, sub.trans inter_subset_left, ?_⟩
  have f : frontier U ⊆ ({q} : Set X)ᶜ := by
    have t := v.isClosed_compl.closure_subset_iff.mpr
      (sub.trans (inter_subset_right.trans d.subset_compl_left))
    rintro x hx (rfl : x = q)
    exact t (frontier_subset_closure hx) qv
  rw [rim_same (subset_insert _ _) isClosed_singleton.isOpen_compl
    (fun _ h => h.2.resolve_left h.1) f]
  exact pre

/-- Joint maximality is equivalent to coverage of the ambient space. See `thm:maximal`. -/
theorem maximal {X : Type} [TopologicalSpace X] [T2Space X] {p : X}
    {o : Prop} {n : ℕ} {A : Fin n → Set X} (hn : 0 < n) (h : Family o p A) :
    Saturated o p A ↔ ∀ x, ∃ i, x ∈ A i := by
  constructor
  · intro sat x
    by_contra! miss
    let i : Fin n := ⟨0, hn⟩
    have xp : x ≠ p := fun e => miss i (e.symm ▸ (h.1 i).1)
    let B (j : Fin n) := A j ∪ {y | y = x ∧ j = i}
    have sub : A ≤ B := fun _ => subset_union_left
    have adm : Family o p B := by
      constructor
      · intro j
        by_cases e : j = i
        · have eq : B j = insert x (A j) := by ext; simp [B, e]
          rw [eq]
          exact (h.1 j).add xp
        · simpa [B, e] using h.1 j
      · rintro j k jk y (jy | ⟨rfl, ji⟩) (ky | ⟨yx, ki⟩)
        · exact h.2 j k jk y jy ky
        · exact (miss _ (yx ▸ jy)).elim
        · exact (miss _ ky).elim
        · exact (jk (ji.trans ki.symm)).elim
    exact miss i (sat.2 B adm sub i (Or.inr ⟨rfl, rfl⟩))
  · intro cover
    refine ⟨h, fun B b s i x xb => ?_⟩
    obtain ⟨j, xj⟩ := cover x
    by_cases e : i = j
    · exact e.symm ▸ xj
    rw [b.2 i j e x xb (s j xj)]
    exact (h.1 i).1

end Arms
