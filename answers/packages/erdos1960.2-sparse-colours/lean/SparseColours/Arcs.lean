module

public import SparseColours.Locks

/-! Support counts for changed warning assignments. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V E : Type*}

/-- Outgoing supports with a continuation on arrivals. An occurrence used in both
directions has a distinct alternative at each of its two users. -/
theorem arc_density (X B : Finset V) (S : Finset E) (outgoing : V → Finset E) (R : ℕ)
    (hB : B ⊆ X)
    (hs : ∀ x ∈ X, outgoing x ⊆ S)
    (hp : ∀ x ∈ X, (outgoing x).Nonempty)
    (hb : ∀ x ∈ B, R + 1 ≤ (outgoing x).card)
    (he : ∀ e ∈ S, (X.filter (fun x => e ∈ outgoing x)).card ≤ 2)
    (hc : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ e ∈ outgoing x, e ∈ outgoing y →
      ∃ f ∈ outgoing y, f ≠ e) :
    2 * X.card + (R - 1) * B.card ≤ 2 * S.card := by
  let w := fun x => if (outgoing x).card = 1 then 2 else 1
  let g := fun x e => if e ∈ outgoing x then w x else 0
  have hv (x : V) (hx : x ∈ X) :
      2 + (if x ∈ B then R - 1 else 0) ≤ ∑ e ∈ S, g x e := by
    have hi : S.filter (fun e => e ∈ outgoing x) = outgoing x := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨hs x hx h, h⟩⟩
    unfold g
    rw [← Finset.sum_filter, hi, Finset.sum_const, smul_eq_mul]
    have hn := Finset.card_pos.mpr (hp x hx)
    unfold w
    by_cases h : x ∈ B
    · have hr := hb x h
      rw [ite_eq_left h]
      split <;> omega
    · rw [ite_eq_right h]
      split <;> omega
  have hu (e : E) (h : e ∈ S) : ∑ x ∈ X, g x e ≤ 2 := by
    unfold g
    rw [← Finset.sum_filter]
    by_cases hex : ∃ y ∈ X, e ∈ outgoing y ∧ (outgoing y).card = 1
    · obtain ⟨y, hy, hye, hyo⟩ := hex
      have hi : X.filter (fun x => e ∈ outgoing x) = {y} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hx, he'⟩ => ?_, ?_⟩
        · by_contra hxy
          obtain ⟨f, hf, hne⟩ := hc x hx y hy hxy e he' hye
          have hgt := Finset.one_lt_card.mpr ⟨f, hf, e, hye, hne⟩
          omega
        · rintro rfl
          exact ⟨hy, hye⟩
      simp [hi, w, hyo]
    · have hw (x : V) (hx : x ∈ X.filter (fun v => e ∈ outgoing v)) : w x = 1 := by
        obtain ⟨hx', hxe⟩ := Finset.mem_filter.mp hx
        exact ite_eq_right (fun ho => hex ⟨x, hx', hxe, ho⟩)
      rw [Finset.sum_congr rfl hw, Finset.sum_const, smul_eq_mul, mul_one]
      exact he e h
  have hlo := Finset.sum_le_sum hv
  have hup := Finset.sum_le_sum hu
  have hi : X.filter (fun x => x ∈ B) = B := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hB h, h⟩⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hi, Finset.sum_comm] at hlo
  simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hlo.trans hup

end

end SparseColours
