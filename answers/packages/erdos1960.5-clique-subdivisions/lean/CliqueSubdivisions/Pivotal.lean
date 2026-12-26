module

public import CliqueSubdivisions.Limit

/-! The exact bias at a first success in a uniform edge ordering. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}


theorem atStep_iff (P : Finset (Fin n) → Prop) (hP : Monotone P)
    (π : Equiv.Perm (Fin n)) (m : Fin n) :
    atStep P π m ↔ π m ∈ pivots P (through π m) := by
  have hm : π m ∈ through π m := mem_image_of_mem π (mem_Iic.mpr le_rfl)
  have he : (through π m).erase (π m) = (Iio m).image π := by
    rw [through,← image_erase π.injective,Iic_erase]
  rw [pivots,mem_filter,he]
  refine ⟨fun h => ⟨hm,h.1,h.2.1⟩,?_⟩
  rintro ⟨_,hp,hn⟩
  refine ⟨hp,hn,?_⟩
  intro i hi h
  apply hn
  apply hP _ h
  apply image_mono
  intro j hj
  exact mem_Iio.mpr ((mem_Iic.mp hj).trans_lt hi)

private theorem prefix_swap (π : Equiv.Perm (Fin n)) (i m : Fin n) (hi : i ∈ Iic m) :
    through (π * Equiv.swap m i) m = through π m := by
  have hin (x : Fin n) (hx : x ∈ Iic m) : Equiv.swap m i x ∈ Iic m := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  ext x
  simp only [through,mem_image,Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨_,hin j hj,he⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨_,hin j hj,by rw [Equiv.swap_apply_self,he]⟩

/-- Deleting the last edge gives exactly the multiplicity of pivotal choices.
Weights can depend arbitrarily on the revealed edge set. -/
theorem reverse_sum (P : Finset (Fin n) → Prop) (hP : Monotone P)
    (m : Fin n) (w : Finset (Fin n) → ℝ) :
    ((m.val : ℝ)+1) * (∑ π : Equiv.Perm (Fin n), if atStep P π m then w (through π m)
      else 0) = ∑ π : Equiv.Perm (Fin n),
        (pivots P (through π m)).card * w (through π m) := by
  let f (π : Equiv.Perm (Fin n)) (i : Fin n) :=
    if π i ∈ pivots P (through π m) then w (through π m) else 0
  have same (i : Fin n) (hi : i ∈ Iic m) : (∑ π, f π i) = ∑ π, f π m := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap m i))
    intro π
    change f π i = f (π * Equiv.swap m i) m
    simp only [f,Equiv.Perm.mul_apply,Equiv.swap_apply_left,prefix_swap π i m hi]
  calc
    _ = ∑ _i ∈ Iic m, ∑ π, f π m := by
      simp [atStep_iff _ hP,f,Fin.card_Iic]
    _ = ∑ i ∈ Iic m, ∑ π, f π i := sum_congr rfl (fun i hi => (same i hi).symm)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro π _
      have h : (∑ i ∈ Iic m, f π i) =
          ∑ e ∈ through π m, if e ∈ pivots P (through π m) then w (through π m) else 0 :=
        by simp only [through,sum_image π.injective.injOn,f]
      rw [h,← sum_filter]
      have he : ((through π m).filter fun e => e ∈ pivots P (through π m)) =
          pivots P (through π m) := by ext; simp [pivots]
      rw [he,sum_const,nsmul_eq_mul]

/-- Cauchy–Schwarz transfers the fixed-step error through the pivotal bias.
The good-profile restriction is kept on both second-moment factors. -/
theorem reverse_bound (P : Finset (Fin n) → Prop) (hP : Monotone P)
    (m : Fin n) (good bad : Finset (Fin n) → Prop) :
    (((m.val : ℝ)+1) * (∑ π : Equiv.Perm (Fin n),
       if atStep P π m ∧ good (through π m) ∧ bad (through π m)
       then (1:ℝ) else 0))^2 ≤
    (∑ π : Equiv.Perm (Fin n), if good (through π m) then
       ((pivots P (through π m)).card : ℝ)^2 else 0) *
    (∑ π : Equiv.Perm (Fin n), if good (through π m) ∧ bad (through π m)
       then (1:ℝ) else 0) := by
  let w (s : Finset (Fin n)) := if good s ∧ bad s then (1:ℝ) else 0
  let f (π : Equiv.Perm (Fin n)) := if good (through π m) then
    ((pivots P (through π m)).card : ℝ) else 0
  let g (π : Equiv.Perm (Fin n)) := w (through π m)
  have he : ((m.val : ℝ)+1) * (∑ π : Equiv.Perm (Fin n),
       if atStep P π m ∧ good (through π m) ∧ bad (through π m)
       then (1:ℝ) else 0) = ∑ π, f π * g π := by
    refine Eq.trans ?_ ((reverse_sum P hP m w).trans ?_)
    · congr 1
      apply sum_congr rfl
      intro π _
      by_cases h : atStep P π m <;> simp [w,h]
    · apply sum_congr rfl
      intro π _
      by_cases h : good (through π m) <;> simp [w,f,g,h]
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq _ f g).trans_eq ?_
  simp [f,g,w,ite_pow]

end

end CliqueSubdivisions
