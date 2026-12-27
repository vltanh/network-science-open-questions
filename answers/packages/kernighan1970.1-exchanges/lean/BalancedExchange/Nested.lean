module

public import BalancedExchange.Bands

@[expose] public section
open Finset
namespace BalancedExchange

open Sum
variable {q m n h p u t : ℕ} {hm : 0 < m}

/-- The first r elements of a fixed enumeration. -/
noncomputable def segment {X : Type} [Fintype X] (e : X ≃ Fin (Fintype.card X)) (r : ℕ) :=
  univ.filter fun x => (e x).val < r

theorem segment_size {X : Type} [Fintype X] (e : X ≃ Fin (Fintype.card X))
    (cap : u ≤ Fintype.card X) : #(segment e u) = u := by
  classical
  have inj : Function.Injective (fun i : Fin u => e.symm ⟨i.val, by omega⟩) := by
    intro i j eq
    have h := e.symm.injective eq
    exact Fin.ext (by simpa using h)
  have eq : segment e u = univ.image (fun i : Fin u => e.symm ⟨i.val, by omega⟩) := by
    ext x
    simp only [segment, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hit
      exact ⟨⟨(e x).val, hit⟩, e.symm_apply_apply x⟩
    · rintro ⟨i, rfl⟩
      simp
  rw [eq, card_image_of_injective _ inj, card_fin]

def rowLength (hm : 0 < m) (p t : ℕ) (i : Fin m) : ℕ :=
  if i ∈ band hm p t then t else t+1

/-- Level t has t+1 slots per free label. The short rows make
    room for a larger prefix of the private clients. -/
noncomputable def level (q n : ℕ) (hm : 0 < m) (p t : ℕ) : Finset (Workers q m n) :=
  (segment (Fintype.equivFin (Clients q n)) (q*(t+1)+p)).disjSum
    ((∅ : Finset (Shared q n)).disjSum
      (univ.filter fun z : Fin m × Fin n => z.2.val < rowLength hm p t z.1))

noncomputable def levelsOf (q n : ℕ) (hm : 0 < m) (p h : ℕ) :=
  (range (h+1)).image (level q n hm p)

theorem level_mem (q n : ℕ) (hm : 0 < m) (p : ℕ) (ht : t ≤ h) :
    level q n hm p t ∈ levelsOf q n hm p h :=
  mem_image_of_mem _ (mem_range.mpr (by omega))

theorem in_level {i : Fin m} {r : Fin n} :
    inr (inr (i,r)) ∈ level q n hm p t ↔ r.val < rowLength hm p t i := by simp [level]

theorem level_free (q n : ℕ) (hm : 0 < m) (p t : ℕ) : FreeSet (level q n hm p t) := by
  intro i
  rw [disjoint_left]
  intro v hv hv'
  obtain ⟨r, rfl⟩ := in_tokens.mp hv'
  simp [level] at hv

theorem level_order (q n : ℕ) (hm : 0 < m) (p : ℕ) (le : u ≤ t) :
    level q n hm p u ⊆ level q n hm p t := by
  intro v hv
  rcases v with (x | (x | ⟨i,r⟩))
  · simp [level, segment] at hv ⊢
    exact hv.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left q (by omega)) _)
  · simp [level] at hv
  · rw [in_level, rowLength] at hv ⊢
    rcases le.eq_or_lt with e | lt
    · rwa [e] at hv
    split_ifs at * <;> omega

theorem levels_lam (q n : ℕ) (hm : 0 < m) (p h : ℕ) :
    Hierarchy (levelsOf q n hm p h) := by
  intro S hs T ht
  obtain ⟨u, _, rfl⟩ := mem_image.mp hs
  obtain ⟨v, _, rfl⟩ := mem_image.mp ht
  rcases le_total u v with le|le
  · exact .inl (level_order _ _ _ _ le)
  · exact .inr (.inl (level_order _ _ _ _ le))

end BalancedExchange
