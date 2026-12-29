module

public import StarGap.IncidenceDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

@[simp] theorem hit_true {P : Prop} (h : P) : hit P = 1 := ite_eq_left h
@[simp] theorem hit_false {P : Prop} (h : ¬ P) : hit P = 0 := ite_eq_right h

theorem hit_nonneg (P : Prop) : 0 ≤ hit P := by unfold hit; split <;> norm_num

theorem hit_le_one (P : Prop) : hit P ≤ 1 := by unfold hit; split <;> norm_num

theorem hit_mono {P Q : Prop} (h : P → Q) : hit P ≤ hit Q := by
  by_cases hp : P
  · rw [hit_true hp, hit_true (h hp)]
  · rw [hit_false hp]
    exact hit_nonneg _

/-- Probability of opening a prescribed subset under the independent law. See `eq:change`. -/
theorem atomCylinder {V : Type} (U e : Finset V) (t : ℝ) (he : e ⊆ U) :
    (∑ S ∈ U.powerset, atom U t S * hit (e ⊆ S)) = t ^ #e := by
  let g : V → ℝ := fun v => if v ∈ e then 0 else 1-t
  calc
    _ = ∑ S ∈ U.powerset, (∏ _ ∈ S, t) * ∏ v ∈ U \ S, g v := by
      refine sum_congr rfl fun S hS => ?_
      by_cases h : e ⊆ S
      · have hg : ∏ v ∈ U \ S, g v = (1-t)^(#U-#S) := by
          rw [← card_sdiff_of_subset (mem_powerset.mp hS), ← prod_const]
          refine prod_congr rfl fun v hv => ite_eq_right ?_
          exact fun hv' => (mem_sdiff.mp hv).2 (h hv')
        rw [hit_true h, mul_one, prod_const, hg, atom]
      · obtain ⟨v, hv, hv'⟩ := not_subset.mp h
        rw [hit_false h, mul_zero, prod_eq_zero (mem_sdiff.mpr ⟨he hv, hv'⟩)
          (show g v = 0 from ite_eq_left hv), mul_zero]
    _ = ∏ v ∈ U, (t + g v) := (prod_add _ _ _).symm
    _ = ∏ v ∈ U, if v ∈ e then t else 1 := by
      refine prod_congr rfl fun v _ => ?_
      unfold g
      split <;> ring
    _ = _ := by rw [prod_ite_mem, inter_eq_right.mpr he, prod_const]

variable {V : Type}

theorem atom_normal (U : Finset V) (t : ℝ) :
    (∑ S ∈ U.powerset, atom U t S) = 1 := by
  simpa using atomCylinder U ∅ t (empty_subset _)

theorem atom_nonneg (U S : Finset V) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ atom U t S := by
  unfold atom
  have := sub_nonneg.mpr ht'
  positivity

theorem tilted_normal (U : Finset V) (t : ℝ) (h : Finset V → ℝ) :
    (∑ S ∈ U.powerset, tilted U t h S) = 1 := by
  simp only [tilted, sum_add_distrib, sum_ite_eq', mem_powerset, empty_subset, ite_true]
  ring

theorem fan_size (U e : Finset V) (he : e ⊆ U) (he' : #e = 2) :
    #(fan U e) = #U - 2 := by
  rw [fan, card_filter_powersetCard_subset _ _ _ he (by omega), he']
  exact Nat.choose_one_right _

theorem atom_ratio (U : Finset V) (t : ℝ) (hm : 3 ≤ #U) (ht : t < 1) :
    t^2 * (1-t)^(#U-2) * (t / (1-t)) = t^3 * (1-t)^(#U-3) := by
  have h := sub_pos.mpr ht
  rw [show #U-2 = #U-3+1 by omega, pow_succ (1-t) (#U-3)]
  field_simp

theorem select_size (U : Finset V) (t : ℝ) (P : Finset V → Prop) (k : ℕ)
    (f : Finset V → ℝ) :
    (∑ S ∈ U.powerset, atom U t S * hit (P S) * (if #S = k then f S else 0)) =
      t^k * (1-t)^(#U-k) * ∑ S ∈ (U.powersetCard k).filter P, f S := by
  rw [powersetCard_eq_filter, sum_filter, sum_filter, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : #S = k
  · by_cases hp : P S <;> simp [atom, h, hp]
  · simp [h]

theorem linear_shift (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : t < 1) (P : Finset V → Prop) :
    (∑ S ∈ U.powerset, atom U t S * hit (P S) * shift U t h S) =
      t^3 * (1-t)^(#U-3) *
        ((∑ F ∈ (U.powersetCard 3).filter P, h F) -
          ∑ e ∈ goodPairs U P, ∑ F ∈ fan U e, h F) := by
  simp only [shift, mul_sub, sum_sub_distrib]
  rw [select_size, select_size, ← mul_sum, ← mul_assoc, atom_ratio _ _ hm ht]
  rfl

theorem quadratic_shift (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : t < 1) (P : Finset V → Prop) :
    (∑ S ∈ U.powerset, atom U t S * hit (P S) * (shift U t h S)^2) =
      t^3 * (1-t)^(#U-3) *
        ((∑ F ∈ (U.powersetCard 3).filter P, (h F)^2) +
          t / (1-t) * ∑ e ∈ goodPairs U P, (∑ F ∈ fan U e, h F)^2) := by
  have hf (S : Finset V) :
      (shift U t h S)^2 =
        (if #S = 3 then (h S)^2 else 0) +
        (if #S = 2 then (t / (1-t))^2 * (∑ F ∈ fan U S, h F)^2 else 0) := by
    unfold shift
    split_ifs <;> first | omega | ring
  simp only [hf, mul_add, sum_add_distrib]
  rw [select_size, select_size, ← mul_sum, pow_two (t / (1-t)),
    ← mul_assoc _ _ (∑ _ ∈ _, _), ← mul_assoc, atom_ratio _ _ hm ht]
  unfold goodPairs
  ring

theorem gather (U : Finset V) (h : Finset V → ℝ)
    (P : Finset V → Prop) (hp : increasing P) :
    (∑ e ∈ goodPairs U P, ∑ F ∈ fan U e, h F) =
    ∑ F ∈ (U.powersetCard 3).filter P, (multiplicity U P F : ℝ) * h F := by
  unfold fan
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  by_cases hf : P F
  · rw [ite_eq_left hf, ← sum_filter]
    simp [multiplicity]
  · rw [ite_eq_right hf]
    refine sum_eq_zero fun e he => ite_eq_right ?_
    exact fun hes => hf (hp hes (mem_filter.mp he).2)

theorem expand_delta (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (P : Finset V → Prop) (h0 : ¬ P ∅) :
    eventMass U.powerset (tilted U t h) P - eventMass U.powerset (atom U t) P =
      2 * (∑ S ∈ U.powerset, atom U t S * hit (P S) * shift U t h S) +
        ∑ S ∈ U.powerset, atom U t S * hit (P S) * (shift U t h S)^2 := by
  unfold eventMass
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases he : S = ∅
  · simp [he, h0]
  · rw [tilted, ite_eq_right he]
    ring

/-- Exact connection change for any increasing event false on the empty set.
See `eq:delta`. -/
theorem starDelta {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : t < 1)
    (P : Finset V → Prop) (hp : increasing P) (h0 : ¬ P ∅) :
    eventMass U.powerset (tilted U t h) P - eventMass U.powerset (atom U t) P =
      t^3 * (1-t)^(#U-3) *
      ((∑ F ∈ (U.powersetCard 3).filter P,
          (-2 * ((multiplicity U P F : ℝ) - 1) * h F + (h F)^2)) +
        t / (1-t) * ∑ e ∈ goodPairs U P, (∑ F ∈ fan U e, h F)^2) := by
  rw [expand_delta _ _ _ _ h0, linear_shift _ _ _ hm ht,
      quadratic_shift _ _ _ hm ht, gather _ _ _ hp]
  simp only [sub_mul, sum_add_distrib, sum_sub_distrib,
    mul_sub, mul_assoc, one_mul, ← mul_sum]
  ring

theorem tilt_pair_zero (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : t < 1) (e : Finset V) (he : e ⊆ U) (he' : #e = 2) :
    (∑ S ∈ U.powerset, atom U t S * hit (e ⊆ S) * shift U t h S) = 0 := by
  suffices ∀ P : Finset V → Prop, (∀ S, P S ↔ e ⊆ S) →
      (∑ S ∈ U.powerset, atom U t S * hit (P S) * shift U t h S) = 0 from
    this (e ⊆ ·) fun _ => Iff.rfl
  intro P hp
  have hg : goodPairs U P = {e} := by
    ext T
    rw [goodPairs, mem_filter, mem_powersetCard, mem_singleton, hp]
    exact ⟨fun hT => (eq_of_subset_of_card_le hT.2 (by rw [he', hT.1.2])).symm,
      fun hT => by subst T; exact ⟨⟨he, he'⟩, Subset.rfl⟩⟩
  have hF : (U.powersetCard 3).filter P = fan U e := by
    ext S
    rw [fan, mem_filter, mem_filter, hp]
  rw [linear_shift U t h hm ht P, hg, sum_singleton, hF, sub_self, mul_zero]

theorem tilted_mean (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : 0 < t) (ht' : t < 1)
    (hs : ∀ S ∈ U.powerset, 0 < 1 + shift U t h S)
    (e : Finset V) (he : traversal U e) :
    (∑ S ∈ U.powerset, tilted U t h S * localVar U t h e S) = 1 := by
  by_cases he0 : e = ∅
  · simpa only [localVar, he0, ite_true, mul_one] using tilted_normal U t h
  have he' := he.2.resolve_left he0
  calc
    _ = (∑ S ∈ U.powerset,
        (atom U t S * hit (e ⊆ S) + atom U t S * hit (e ⊆ S) * shift U t h S)) / t^2 := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun S hS => ?_
      by_cases h0 : S = ∅
      · simp [h0, localVar, he0]
      · rw [localVar, ite_eq_right he0, tilted, ite_eq_right h0, add_zero]
        have := hs S hS
        field_simp
    _ = 1 := by
      rw [sum_add_distrib, tilt_pair_zero U t h hm ht' e he.1 he', add_zero,
        atomCylinder U e t he.1, he', div_self (by positivity)]

/-- Normalization and the exact first and mixed moments in Lemma `lem:gram`. -/
theorem starGram {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : 0 < t) (ht' : t < 1)
    (hs : ∀ S ∈ U.powerset, 0 < 1 + shift U t h S)
    (e f : Finset V) (he : traversal U e) (hf : traversal U f) :
    (∑ S ∈ U.powerset, tilted U t h S) = 1 ∧
    (∑ S ∈ U.powerset, tilted U t h S * localVar U t h e S) = 1 ∧
    (∑ S ∈ U.powerset, tilted U t h S *
      (localVar U t h e S * localVar U t h f S)) = (t⁻¹)^#(e ∩ f) := by
  refine ⟨tilted_normal U t h, tilted_mean U t h hm ht ht' hs e he, ?_⟩
  by_cases he0 : e = ∅
  · subst e
    simpa [localVar] using tilted_mean U t h hm ht ht' hs f hf
  by_cases hf0 : f = ∅
  · subst f
    simpa [localVar] using tilted_mean U t h hm ht ht' hs e he
  calc
    _ = (∑ S ∈ U.powerset, atom U t S * hit (e ∪ f ⊆ S)) / (t^2 * t^2) := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun S hS => ?_
      by_cases hem : e ⊆ S
      · by_cases hfm : f ⊆ S
        · have h0 : S ≠ ∅ := fun h0 => he0 (subset_empty.mp (h0 ▸ hem))
          rw [tilted, ite_eq_right h0, localVar, localVar, ite_eq_right he0,
            ite_eq_right hf0, hit_true hem, hit_true hfm, hit_true (union_subset hem hfm)]
          have := hs S hS
          field_simp
          ring
        · have hno : ¬ e ∪ f ⊆ S := fun h0 => hfm (subset_union_right.trans h0)
          simp [localVar, hf0, hfm, hno]
      · have hno : ¬ e ∪ f ⊆ S := fun h0 => hem (subset_union_left.trans h0)
        simp [localVar, he0, hem, hno]
    _ = _ := by
      rw [atomCylinder U _ t (union_subset he.1 hf.1), inv_pow, ← one_div,
        div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
        card_union_add_card_inter, he.2.resolve_left he0, hf.2.resolve_left hf0, pow_add]

end StarGap
