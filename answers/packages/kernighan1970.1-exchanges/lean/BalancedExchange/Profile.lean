module

public import BalancedExchange.Stairs

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {n : ℕ}
  {f : Fin n → B} {a : Fin (n-1)} {s t : Fin n}

theorem initial_blank_stair (f : Fin n → B) (a : Fin (n-1)) (t : Fin n) :
    blank initial (stair f a t) = 1 := by
  have eq : stair f a t ∩ block initial none = {Sum.inr a} := by
    ext x
    rcases x with ⟨i,r⟩ | b <;> simp [mem_inr, in_block, initial]
  simp [blank, countAt, eq]

theorem initial_stair (f : Fin n → B) (a : Fin (n-1)) (t : Fin n) (i : B) :
    tally initial (stair f a t) i = (t.val : ℤ) + 1 - tick (f t) i := by
  let k := if f t = i then t.val else t.val + 1
  let g (r : Fin k) : Lane n B :=
    Sum.inl (i, ⟨r.val, by have := r.isLt; unfold k at this; split at this <;> omega⟩)
  have eq : stair f a t ∩ block initial (some i) = univ.image g := by
    ext x
    rcases x with ⟨j,s⟩ | b
    · rw [mem_inter, mem_inl, in_block]
      simp only [initial, Option.some.injEq, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl⟩
        have hlt : s.val < k := by
          unfold k
          rcases h with small | ⟨rfl,ne⟩
          · split <;> omega
          · rw [ite_eq_right (Ne.symm ne)]
            omega
        exact ⟨⟨s.val, hlt⟩, rfl⟩
      · rintro ⟨r, hr⟩
        have lt := r.isLt
        simp only [g, Sum.inl.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨?_, rfl⟩
        unfold k at lt
        simp only [Fin.ext_iff]
        split at lt <;> grind
    · simp [in_block, initial, g]
  have inj : Function.Injective g := by
    intro r s h
    simp only [g, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at h
    exact Fin.ext h.2
  rw [tally, countAt, eq, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  unfold k tick
  split <;> omega

theorem initial_even (f : Fin n → B) (a : Fin (n-1)) :
    ∀ S ∈ stairs f a, Equitable initial S := by
  intro S hs i j
  obtain ⟨t, _, rfl⟩ := mem_image.mp hs
  change tally initial _ _ ≤ tally initial _ _ + 1
  rw [initial_stair, initial_stair]
  unfold tick
  split_ifs <;> omega

theorem stair_total (f : Fin n → B) (a : Fin (n-1)) (t : Fin n) :
    (#(stair f a t) : ℤ) = ∑ _ : B, ((t.val : ℤ)+1) := by
  rw [← count_total initial, initial_blank_stair]
  simp_rw [initial_stair]
  rw [sum_sub_distrib]
  simp only [tick, sum_ite_eq, mem_univ, ite_true]
  omega

theorem stair_value (f : Fin n → B) (a : Fin (n-1)) (t : Fin n) :
    value initial (stair f a t) + 2 * (t.val : ℤ) = ∑ _ : B, ((t.val : ℤ)+1)^2 := by
  have h (i : B) : tally initial (stair f a t) i ^ 2 =
      ((t.val : ℤ)+1)^2 - (if f t = i then 2*(t.val : ℤ)+1 else 0) := by
    rw [initial_stair, tick]
    split <;> ring
  rw [value, initial_blank_stair, squares]
  simp_rw [h]
  rw [sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
  ring

end BalancedExchange
