module

public import RodIntegrals.Anchor

/-! Cuts of a fractional order parameterize the chambers of the complete graph. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n q : ℕ}


/-- Vertex u is the last vertex at the higher level. The all-equal choice
is represented by the last rank. -/
def cut (o : Fin n) (π : Ranks n) (u : Fin n) : Heights n :=
  fun i => ⟨n + (if π i ≤ π u then 1 else 0) - (if π o ≤ π u then 1 else 0),
    by split_ifs <;> omega⟩

private theorem cut_val (o : Fin n) (π : Ranks n) (u i : Fin n) :
    (cut o π u i).val + (if π o ≤ π u then 1 else 0) =
      n + (if π i ≤ π u then 1 else 0) := by
  simp only [cut]
  split_ifs <;> omega

theorem cut_live (o : Fin n) (π : Ranks n) (u : Fin n) :
    Chamber ⊤ o (cut o π u) π := by
  constructor
  · simp only [cut]; split <;> omega
  · intro i j _
    have hi := cut_val o π u i
    have hj := cut_val o π u j
    change (cut o π u i).val ≤ (cut o π u j).val + 1 ∧
      ((cut o π u i).val = (cut o π u j).val + 1 → π i < π j)
    split_ifs at hi hj <;> omega

/-- Heights differ by one exactly across the cut. -/
theorem cut_gap (o : Fin n) (π : Ranks n) (u i j : Fin n) :
    (cut o π u i).val = (cut o π u j).val + 1 ↔ π i ≤ π u ∧ π u < π j := by
  have hi := cut_val o π u i
  have hj := cut_val o π u j
  split_ifs at hi hj <;> omega

theorem cut_inj (o : Fin n) (π : Ranks n) : Function.Injective (cut o π) := by
  intro u v he
  apply π.injective
  rcases lt_trichotomy (π u) (π v) with h | h | h
  · have hm := (cut_gap o π u u v).mpr ⟨le_rfl, h⟩
    rw [he, cut_gap] at hm
    exact (lt_irrefl _ hm.2).elim
  · exact h
  · have hm := (cut_gap o π v v u).mpr ⟨le_rfl, h⟩
    rw [← he, cut_gap] at hm
    exact (lt_irrefl _ hm.2).elim

theorem cut_exists (o : Fin n) (π : Ranks n) (h : Heights n) (hc : Chamber ⊤ o h π) :
    ∃ u, cut o π u = h := by
  obtain ⟨v, _, hv⟩ := exists_max_image univ h ⟨o, mem_univ _⟩
  let s := univ.filter fun i => h i = h v
  obtain ⟨u, hu, hlast⟩ := exists_max_image s π ⟨v, by simp [s]⟩
  have hu' := (mem_filter.mp hu).2
  have hi (i : Fin n) :
      (h i).val + 1 = (h u).val + (if π i ≤ π u then 1 else 0) := by
    have hle : h i ≤ h u := hu'.symm ▸ hv i (mem_univ _)
    by_cases he : h i = h u
    · have hmem : i ∈ s := mem_filter.mpr ⟨mem_univ _, he.trans hu'⟩
      rw [ite_eq_left (hlast i hmem), he]
    · have hne : u ≠ i := fun hj => he (congrArg h hj.symm)
      have hgap : (h u).val ≤ (h i).val + 1 ∧
          ((h u).val = (h i).val + 1 → π u < π i) :=
        hc.2 u i ((SimpleGraph.top_adj _ _).mpr hne)
      split <;> omega
  refine ⟨u, ?_⟩
  funext i
  apply Fin.ext
  have hr := hc.1
  have hi' := hi i
  have ho' := hi o
  have hcut := cut_val o π u i
  omega

theorem cut_sum (o : Fin n) (π : Ranks n) (F : Heights n → ℝ) :
    (∑ h : Heights n, if Chamber ⊤ o h π then F h else 0) = ∑ i, F (cut o π i) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => cut o π i) (fun i _ => mem_filter.mpr ⟨mem_univ _, cut_live o π i⟩)
    (fun _ _ _ _ he => cut_inj o π he) ?_ (fun _ _ => rfl)
  intro h hh
  obtain ⟨i, he⟩ := cut_exists o π h (mem_filter.mp hh).2
  exact ⟨i, mem_univ _, he⟩

theorem complete_volume (o : Fin n) : exactVolume ⊤ o = n := by
  unfold exactVolume count
  rw [sum_comm]
  simp_rw [cut_sum o _ (fun _ => (1 : ℝ))]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Ranks, Fintype.card_perm]
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp

end

end RodIntegrals
