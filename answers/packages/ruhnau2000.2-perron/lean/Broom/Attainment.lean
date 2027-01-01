module

public import Broom.Handles

@[expose] public section
open Finset
noncomputable section

namespace Broom

open SimpleGraph
open scoped Classical

private def suffix (m i : ℕ) : Finset (Fin 5 ⊕ Fin (m+1)) :=
  univ.filter (fun v => match v with
    | .inl _ => False
    | .inr j => i < j.val)

private def along (m i : ℕ) (h : i ≤ m) : Fin 5 ⊕ Fin (m+1) :=
  .inr ⟨i, by omega⟩

private lemma concreteArm (m i : ℕ) (h : i < m) :
    Handle (broomGraph m) (along m i h.le) (along m (i+1) h) (suffix m i) := by
  by_cases t : i+1 = m
  · have s : suffix m i = {along m (i+1) h} := by
      ext v
      cases v <;> simp [suffix, along, Fin.ext_iff]
      omega
    rw [s]
    apply Handle.tip
    · simp [along, Fin.ext_iff]
    ext v
    rw [mem_neighborFinset, broomGraph, fromRel_adj]
    cases v <;> simp [along, Fin.ext_iff]
    omega
  · have k : i+1 < m := by omega
    have rest := concreteArm m (i+1) k
    have s : suffix m i = insert (along m (i+1) h) (suffix m (i+1)) := by
      ext v
      cases v <;> simp [suffix, along, Fin.ext_iff]
      omega
    rw [s]
    apply Handle.step _ _ _ rest
    · simp [along, suffix, Fin.ext_iff]
    · simp [along, suffix]
    ext v
    rw [mem_neighborFinset, broomGraph, fromRel_adj]
    cases v <;> simp [along, Fin.ext_iff]
    omega
termination_by m-i

private lemma concreteBroom (m : ℕ) (h : 0 < m) :
    RootBroom (broomGraph m) (.inr 0) m := by
  let L : Finset (Fin 5 ⊕ Fin (m+1)) := univ.map Function.Embedding.inl
  let p : Fin 5 ⊕ Fin (m+1) := .inr 0
  have a := concreteArm m 0 h
  have card : #L = 5 := by simp [L]
  have d : Disjoint (suffix m 0) L := by
    apply Finset.disjoint_left.mpr
    intro v hv
    cases v <;> simp [suffix, L, mem_map] at *
  have t : suffix m 0 ∪ L = univ.erase p := by
    ext v
    cases v <;> simp [suffix, L, p, mem_map, Fin.ext_iff, -Fin.val_eq_zero_iff]
    exact Nat.pos_iff_ne_zero
  have k : #(suffix m 0) = m := by
    have b := congrArg Finset.card t
    rw [card_union_of_disjoint d, card, card_erase_of_mem (mem_univ p), card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at b
    omega
  refine ⟨along m 1 h, suffix m 0, L, a, k, card, d, t, ?_, ?_⟩
  · ext v
    rw [mem_neighborFinset, broomGraph, fromRel_adj]
    cases v <;> simp [along, L, mem_map, Fin.ext_iff, -Fin.val_eq_zero_iff]
    omega
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    ext z
    rw [mem_neighborFinset, broomGraph, fromRel_adj]
    cases z <;> simp

/-- The explicit five-leaf broom is connected and realizes the claimed cost. See `thm:main`. -/
theorem broomAttainment (m : ℕ) (h : 3 ≤ m) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ m) :
    Fintype.card (Fin 5 ⊕ Fin (m+1)) = m+6 ∧ (broomGraph m).Connected ∧
    RootBroom (broomGraph m) (.inr 0) m ∧
    ∃ w : Fin 5 ⊕ Fin (m+1) → ℝ, Peak (broomGraph m) (.inr 0) μ w ∧
      pathCost m μ = ∑ v, w v := by
  have b := concreteBroom m (by omega)
  obtain ⟨w,E⟩ := b.eigen hm he
  refine ⟨?_, b.connected, b, w, E, (b.mass E hm).2⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

end Broom
