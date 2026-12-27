module

public import SparseColours.Wedges

/-! Star identification and deterministic class growth for ordinary colouring. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

omit [NeZero q] in
theorem different_other {v : V} {e : Pair V} (h : incident v e = true) :
    v ≠ other v e := by
  have hne := (Finset.mem_offDiag.mp e.property).2.2
  have ho : v = e.val.1 ∨ v = e.val.2 := by simpa [incident] using h
  unfold other
  split <;> grind

theorem active_partner {x : Multiset (Pair V)} {v : V} (h : v ∈ active q x) :
    ∃ w, v ≠ w ∧ tied q x v w := by
  obtain ⟨e, hi, hf⟩ := (Finset.mem_filter.mp h).2
  refine ⟨other v e, different_other hi, ?_⟩
  intro c hc
  have he := (fatal_iff q x e).mp hf c hc
  have ho : v = e.val.1 ∨ v = e.val.2 := by simpa [incident] using hi
  unfold other
  split <;> grind

theorem identify_fails (hq : 3 ≤ q) (x : Multiset (Pair V)) (u : V)
    (hu : u ∈ active q x) : ¬quotientOK q (opt q x) x u := by
  obtain ⟨v, hne, hforce⟩ := active_partner q hu
  rintro ⟨c, a, hc, hm⟩
  have hlt : ({a, c v} : Finset (Fin q)).card < (Finset.univ : Finset (Fin q)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_le_two) (show 2 < q from hq)
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  let c' := fun w : V => if u = w then d else c w
  have hav : ∀ e ∈ x, incident u e = true → d ≠ c (other u e) := by
    intro e he hi
    rw [hm e he hi]
    exact hd.1
  have he : cost q x c' = opt q x :=
    le_antisymm ((recolour q x u c d hav).le.trans hc) (opt_le q x c')
  have hbad := hforce c' he
  exact hd.2 (by simpa [c', hne] using hbad)

theorem survives {x : Multiset (Pair V)} {e : Pair V}
    (h : opt q (e ::ₘ x) = opt q x) (c : V → Fin q) :
    cost q (e ::ₘ x) c = opt q (e ::ₘ x) ↔
    cost q x c = opt q x ∧ c e.val.1 ≠ c e.val.2 := by
  have hc := opt_le q x c
  rw [cost_cons, h]
  split <;> grind

theorem class_after_incident (x : Multiset (Pair V)) (e : Pair V) (v : V)
    (h : opt q (e ::ₘ x) = opt q x) :
    tied q (e ::ₘ x) e.val.1 v ↔ branch q x e.val.1 e.val.2 v := by
  constructor
  · intro ht c hc
    by_cases he : c e.val.1 = c e.val.2
    · exact Or.inl he
    · exact Or.inr (ht c ((survives q h c).mpr ⟨hc, he⟩))
  · intro hb c hc
    obtain ⟨ho, hne⟩ := (survives q h c).mp hc
    exact (hb c ho).resolve_left hne

theorem class_common (x : Multiset (Pair V)) (e : Pair V) (u v : V)
    (h : opt q (e ::ₘ x) = opt q x) (ha : branch q x u e.val.1 v)
    (hb : branch q x u e.val.2 v) : tied q (e ::ₘ x) u v := by
  intro c hc
  obtain ⟨ho, hne⟩ := (survives q h c).mp hc
  by_contra hdiff
  exact hne (((ha c ho).resolve_right hdiff).symm.trans ((hb c ho).resolve_right hdiff))

end

end SparseColours
