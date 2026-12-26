module

public import OrderedFlags.Defs

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

private lemma separating {n : ℕ} {f : Fin n → Flag F V}
    (hf : ∀ i j, i < j → Arc (f i) (f j)) (i : Fin n) :
    ∃ a : Dual F V, a (f i).val.1 ≠ 0 ∧ ∀ j, i < j → a (f j).val.1 = 0 := by
  by_cases h : i.val + 1 < n
  · let k : Fin n := ⟨i.val + 1, h⟩
    have hik : i < k := by change i.val < i.val + 1; omega
    refine ⟨(f i).val.2 - (f k).val.2, ?_, fun j hij => ?_⟩
    · rw [LinearMap.sub_apply, (f i).property]
      exact sub_ne_zero.mpr (hf i k hik).2.symm
    rw [LinearMap.sub_apply, (hf i j hij).1]
    have hkj : k ≤ j := show i.val + 1 ≤ j.val from hij
    rcases hkj.eq_or_lt with rfl|hlt
    · rw [(f k).property, sub_self]
    · rw [(hf k j hlt).1, sub_self]
  refine ⟨(f i).val.2, ?_, fun j hij => by omega⟩
  rw [(f i).property]
  exact one_ne_zero

lemma no_longer_clique [FiniteDimensional F V] {n : ℕ} {f : Fin n → Flag F V}
    (hf : ∀ i j, i < j → Arc (f i) (f j)) : n ≤ finrank F V := by
  have hl : LinearIndependent F (fun i => (f i).val.1) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    by_contra h
    let z := s.filter fun j => g j ≠ 0
    have hz : z.Nonempty := ⟨i, mem_filter.mpr ⟨hi,h⟩⟩
    let k := z.min' hz
    obtain ⟨hk,hgk⟩ := mem_filter.mp (show k ∈ z from min'_mem _ _)
    obtain ⟨a,ha,H⟩ := separating hf k
    apply congrArg a at hg
    rw [map_zero, map_sum, sum_eq_single_of_mem k hk, map_smul, smul_eq_mul] at hg
    · exact (mul_ne_zero hgk ha) hg
    intro j hj hjk
    by_cases hj0 : g j = 0
    · simp [hj0]
    have hkj : k ≤ j := min'_le _ _ (mem_filter.mpr ⟨hj,hj0⟩)
    rw [map_smul,H j (lt_of_le_of_ne hkj hjk.symm),smul_zero]
  simpa using hl.fintype_card_le_finrank

theorem clique_bound [FiniteDimensional F V] {n : ℕ} (f : Fin n → Flag F V) :
    (flagGraph f).CliqueFree (finrank F V + 1) := by
  intro S hS
  let e := S.orderEmbOfFin hS.card_eq
  have H : ∀ i j, i < j → Arc ((f ∘ e) i) ((f ∘ e) j) := by
    intro i j hij
    have h := e.strictMono hij
    have a := hS.isClique (S.orderEmbOfFin_mem hS.card_eq i)
      (S.orderEmbOfFin_mem hS.card_eq j) h.ne
    exact (a.resolve_right fun h' => h.not_ge h'.1.le).2
  exact (Nat.not_succ_le_self _) (no_longer_clique H)

end
end OrderedFlags
