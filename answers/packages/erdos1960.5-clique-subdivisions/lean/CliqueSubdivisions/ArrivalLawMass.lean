module

public import CliqueSubdivisions.ArrivalLawIncrement

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Histogram

variable {m : ℕ} {D : Fin (m+1) → ℕ} {a : Fin (m+1) → ℝ} {j i : Fin (m+1)}

def atCount (j : Fin (m+1)) (b : ℕ) (E : (Fin (m+1) → ℕ) → Prop)
    (z : Fin (m+1) → ℕ) := z j = b ∧ E z

def eventWeight (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ) (E : (Fin (m+1) → ℕ) → Prop)
    (z : Fin (m+1) → ℕ) := if E (cumulative D z) then poissonVector a z else 0

lemma weight_nonneg (ha : ∀ i, 0 ≤ a i) (D : Fin (m+1) → ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) (z : Fin (m+1) → ℕ) :
    0 ≤ eventWeight D a E z := ite_nonneg (vector_nonneg ha z) le_rfl

lemma weight_sum (ha : ∀ i, 0 ≤ a i) (D : Fin (m+1) → ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) : Summable (eventWeight D a E) := by
  refine Summable.of_nonneg_of_le (weight_nonneg ha D E) ?_ (vector_sum a).summable
  intro z
  unfold eventWeight
  split
  · exact le_rfl
  exact vector_nonneg ha _

lemma law_congr {E F : (Fin (m+1) → ℕ) → Prop}
    (h : ∀ z, E (cumulative D z) ↔ F (cumulative D z)) :
    arrivalMass D a E = arrivalMass D a F := by
  apply tsum_congr
  intro z
  simp only [h]

lemma law_total (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ) (E : Prop) :
    arrivalMass D a (fun _ => E) = if E then 1 else 0 := by
  by_cases h : E
  · simp [arrivalMass,h,(vector_sum a).tsum_eq]
  simp [arrivalMass,h]

lemma law_sum (ha : ∀ i, 0 ≤ a i) (D : Fin (m+1) → ℕ) (j : Fin (m+1))
    (E : (Fin (m+1) → ℕ) → Prop) :
    HasSum (fun b => arrivalMass D a (atCount j b E)) (arrivalMass D a E) := by
  let f (p : (Fin (m+1) → ℕ) × ℕ) :=
    if cumulative D p.1 j = p.2 then eventWeight D a E p.1 else 0
  have hf : 0 ≤ f := fun _ => ite_nonneg (weight_nonneg ha D E _) le_rfl
  have ht (z : Fin (m+1) → ℕ) : ∑' b, f (z,b) = eventWeight D a E z := by
    exact (hasSum_ite_eq' (cumulative D z j) (eventWeight D a E z)).tsum_eq
  have hs : Summable f := by
    rw [summable_prod_of_nonneg hf]
    constructor
    · intro z
      exact (hasSum_ite_eq' (cumulative D z j) (eventWeight D a E z)).summable
    simp only [ht]
    exact weight_sum ha D E
  have hv : Summable (fun b => arrivalMass D a (atCount j b E)) := by
    convert hs.prod_symm.prod using 1
    funext b
    apply tsum_congr
    intro z
    by_cases hb : cumulative D z j = b <;> simp [f,eventWeight,atCount,hb]
  apply hv.hasSum_iff.mpr
  symm
  calc
    _ = ∑' z, ∑' b, f (z,b) := by simp only [ht];rfl
    _ = _ := by
      rw [← Summable.tsum_comm (f := fun z b => f (z,b)) hs]
      apply tsum_congr
      intro b
      apply tsum_congr
      intro z
      by_cases hb : cumulative D z j = b <;> simp [f,eventWeight,atCount,hb]

lemma marked_summable (ha : ∀ i, 0 ≤ a i) (hj : Last D j) (hi : i ∈ group D j)
    (E : (Fin (m+1) → ℕ) → Prop) (b : ℕ) :
    Summable (fun z => (z i:ℝ) * eventWeight D a (atCount j b E) z) := by
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (Nat.cast_nonneg _)
    (weight_nonneg ha D _ _)) ?_ ((weight_sum ha D (atCount j b E)).mul_left (b:ℝ))
  intro z
  by_cases he : atCount j b E (cumulative D z)
  · exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((coordinate_le hj hi z).trans_eq he.1)) (weight_nonneg ha D _ _)
  simp only [eventWeight,ite_eq_right he,mul_zero,le_refl]

lemma marked_sum (hj : Last D j) (hi : i ∈ group D j)
    (a : Fin (m+1) → ℝ) (E : (Fin (m+1) → ℕ) → Prop) (b : ℕ) :
    (∑' z, (z i:ℝ) * eventWeight D a
      (atCount j (b+1) (fun y => E (truncate D (D j) y))) z) =
      a i * arrivalMass D a (atCount j b (fun y => E (truncate D (D j) y + jumpAt D i))) := by
  rw [← (increase_injective i).tsum_eq,arrivalMass,← tsum_mul_left]
  · apply tsum_congr
    intro z
    have he : cumulative D (increase i z) j = cumulative D z j + 1 := by
      rw [increase_counts,Pi.add_apply,last_jump hj hi]
    simp only [eventWeight,mul_ite,mul_zero,vector_step]
    congr 1
    simp only [atCount,he,Nat.add_right_cancel_iff,increase_mask hi]
  intro z hz
  apply increase_range
  intro h
  exact hz (by simp [h])

lemma law_step (ha : ∀ i, 0 ≤ a i) (hj : Last D j)
    (E : (Fin (m+1) → ℕ) → Prop) (b : ℕ) :
    (b+1:ℝ) * arrivalMass D a (atCount j (b+1) (fun y => E (truncate D (D j) y))) =
      ∑ i ∈ group D j, a i * arrivalMass D a
        (atCount j b (fun y => E (truncate D (D j) y + jumpAt D i))) := by
  let P (y : Fin (m+1) → ℕ) := E (truncate D (D j) y)
  let f (i : Fin (m+1)) z := (z i:ℝ) * eventWeight D a (atCount j (b+1) P) z
  calc
    _ = ∑' z, ∑ i ∈ group D j, f i z := by
      rw [arrivalMass,← tsum_mul_left]
      apply tsum_congr
      intro z
      unfold f
      rw [← sum_mul,← Nat.cast_sum,← total_in_group hj]
      by_cases he : atCount j (b+1) P (cumulative D z)
      · exact congrArg (· * eventWeight D a (atCount j (b+1) P) z)
          (show (b+1:ℝ) = cumulative D z j by exact_mod_cast he.1.symm)
      change (_ * eventWeight D a (atCount j (b+1) P) z) = _
      simp only [eventWeight,ite_eq_right he,mul_zero]
    _ = ∑ i ∈ group D j, ∑' z, f i z :=
      Summable.tsum_finsetSum (f := f) (fun _ hi => marked_summable ha hj hi _ _)
    _ = _ := sum_congr rfl fun _ hi => marked_sum hj hi a E b

end

end CliqueSubdivisions.Arrival
