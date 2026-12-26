module

public import CliqueSubdivisions.CoreLaw

/-! A uniform factorial-moment bound for weighted degrees. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

variable {s R : ℕ}


private def resetAt (i : Fin s) (j : Fin (R+2)) :
    (Fin s → Fin (R+2)) ≃ (Fin s → Fin (R+2)) :=
  Equiv.piCongrRight (fun k : Fin s => if k = i then Equiv.swap j 0 else Equiv.refl _)

private theorem keep_elsewhere (x : Fin s → Fin (R+2)) (j : Fin (R+2))
    {i k : Fin s} (h : k ≠ i) : resetAt i j x k = x k := by
  simp [resetAt,Equiv.piCongrRight_apply,Pi.map,h]

private def piece (t d : ℕ) (S : Finset (Fin s)) (x : Fin s → Fin (R+2)) : ℝ :=
  if (∑ k, (x k).val) = t ∧ (∀ k ∈ S, d ≤ (x k).val)
    then ∏ k, coeff (x k).val else 0

private theorem piece_nonneg (t d : ℕ) (S : Finset (Fin s)) (x : Fin s → Fin (R+2)) :
    0 ≤ piece t d S x := by
  unfold piece
  split
  · apply prod_nonneg
    intro k _
    unfold coeff
    positivity
  · exact le_rfl

private theorem piece_bound (t d : ℕ) (S : Finset (Fin s)) (i : Fin s)
    (hi : i ∉ S) (j : Fin (R+2)) (x : Fin s → Fin (R+2)) :
    (if x i = j then piece t d (insert i S) x else 0) ≤
      if d ≤ j.val ∧ j.val ≤ t then
        coeff j.val * piece (t-j.val) d S (resetAt i j x) else 0 := by
  have hn : 0 ≤ coeff j.val * piece (t-j.val) d S (resetAt i j x) :=
    mul_nonneg (by unfold coeff; positivity) (piece_nonneg _ _ _ _)
  by_cases hj : x i = j
  · rw [ite_eq_left hj]
    unfold piece
    split
    · rename_i h
      obtain ⟨ht,hd⟩ := h
      have h1 : resetAt i j x i = 0 := by
        simp [resetAt,Equiv.piCongrRight_apply,Pi.map,hj]
      have h2 : d ≤ j.val := hj ▸ hd i (mem_insert_self _ _)
      have h3 : (∑ k, (resetAt i j x k).val) + j.val = t := by
        rw [← ht,← sum_erase_add univ (fun k => (x k).val) (mem_univ i),
            ← sum_erase_add univ (fun k => (resetAt i j x k).val) (mem_univ i),
            h1,hj,Fin.val_zero,add_zero]
        congr 1
        exact sum_congr rfl fun k hk => congrArg Fin.val (keep_elsewhere x j (mem_erase.mp hk).1)
      have h4 : ∀ k ∈ S, d ≤ (resetAt i j x k).val := by
        intro k hk
        rw [keep_elsewhere x j (show k ≠ i from fun he => hi (he ▸ hk))]
        exact hd k (mem_insert_of_mem hk)
      have hp : (∏ k ∈ univ.erase i, coeff (resetAt i j x k).val) =
          ∏ k ∈ univ.erase i, coeff (x k).val :=
        prod_congr rfl fun k hk => by rw [keep_elsewhere x j (mem_erase.mp hk).1]
      have h5 : j.val ≤ t := by omega
      have h6 : (∑ k, (resetAt i j x k).val) = t-j.val := by omega
      rw [ite_eq_left (And.intro h2 h5),ite_eq_left (And.intro h6 h4),
        ← prod_erase_mul univ (fun k => coeff (x k).val) (mem_univ i),
        ← prod_erase_mul univ (fun k => coeff (resetAt i j x k).val) (mem_univ i),
        hp,hj,h1,Fin.val_zero,show coeff 0 = 1 by norm_num [coeff,Nat.factorial],mul_one,
        mul_comm]
    · split
      · exact hn
      · exact le_rfl
  · rw [ite_eq_right hj]
    split
    · exact hn
    · exact le_rfl

private theorem split_weight (t d : ℕ) (S : Finset (Fin s)) (i : Fin s) (hi : i ∉ S) :
    restrictedWeight s R t d (insert i S) ≤
    ∑ j : Fin (R+2), if d ≤ j.val ∧ j.val ≤ t then
      coeff j.val * restrictedWeight s R (t-j.val) d S else 0 := by
  change (∑ x : Fin s → Fin (R+2), piece t d (insert i S) x) ≤ _
  rw [← sum_fiberwise univ (fun x : Fin s → Fin (R+2) => x i)]
  apply sum_le_sum
  intro j _
  rw [sum_filter]
  refine (sum_le_sum (fun x _ => piece_bound t d S i hi j x)).trans_eq ?_
  split
  · simp only [← mul_sum]
    exact congrArg (coeff j.val * ·) ((resetAt i j).sum_comp (piece (t-j.val) d S))
  · simp only [sum_const_zero]

private theorem restriction_aux (u d : ℕ) (hu : u < s) (S : Finset (Fin s))
    (t : ℕ) (ht : t ≤ u) :
    let z := 3 * (u : ℝ) / (s-u : ℝ)
    restrictedWeight s R t d S ≤
      (∑ j : Fin (R+2), if d ≤ j.val then coeff j.val * z^j.val else 0)^S.card *
       (z^(u-t) * weight s R u) := by
  let z : ℝ := 3 * u / (s-u : ℝ)
  have hz : 0 ≤ z := by
    have hp : 0 < (s : ℝ) - u := sub_pos.mpr (by exact_mod_cast hu)
    unfold z
    positivity
  let f (j : Fin (R+2)) := if d ≤ j.val then coeff j.val * z^j.val else 0
  have hf (j : Fin (R+2)) : 0 ≤ f j := by
    unfold f
    split
    · exact mul_nonneg (by unfold coeff; positivity) (pow_nonneg hz _)
    · exact le_rfl
  change restrictedWeight s R t d S ≤ (∑ j, f j)^S.card * (z^(u-t) * weight s R u)
  induction S using Finset.induction_on generalizing t with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    have h := weight_iteration s R u (u-t) hu (by omega)
    rw [Nat.sub_sub_self ht] at h
    simpa [z,restrictedWeight,weight] using h
  | @insert i S hi ih =>
    refine (split_weight _ _ _ _ hi).trans ?_
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc,sum_mul]
    apply sum_le_sum
    intro j _
    split
    · rename_i h
      have hle := ih (t-j.val) (by omega)
      refine (mul_le_mul_of_nonneg_left hle (show 0 ≤ coeff j.val by unfold coeff; positivity)).trans_eq ?_
      have hu' : u - (t-j.val) = j.val + (u-t) := by omega
      rw [hu',pow_add]
      have he : f j = coeff j.val * z^j.val := ite_eq_left h.1
      rw [he]
      ring
    · have hp := sum_nonneg (s := univ) (fun j _ => hf j)
      exact mul_nonneg (hf j) (mul_nonneg (pow_nonneg hp _)
        (mul_nonneg (pow_nonneg hz _) (weight_nonneg _ _ _)))

/-- Joint upper bound for elevated surpluses at specified core vertices. -/
theorem restriction_bound (s R u d : ℕ) (hu : u < s) (S : Finset (Fin s)) :
    restrictedWeight s R u d S ≤
      (∑ j : Fin (R+2), if d ≤ j.val then
        coeff j.val * (3 * (u : ℝ) / (s-u : ℝ))^j.val else 0)^S.card *
        weight s R u := by
  simpa using (restriction_aux (R:=R) u d hu S u le_rfl)

private theorem selection (d a : ℕ) (x : Fin s → Fin (R+2)) :
    ((univ : Finset (Fin s)).powersetCard a).filter
      (fun S => ∀ i ∈ S, d ≤ (x i).val) =
      (univ.filter fun i => d ≤ (x i).val).powersetCard a := by
  ext S
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩,ha⟩
  · rintro ⟨h,ha⟩
    exact ⟨ha,fun i hi => (mem_filter.mp (h hi)).2⟩

/-- Upper binomial moments before the simplicity comparison.
The left side uses unnormalized weights at total surplus u. -/
theorem weighted_moment (s R u d a : ℕ) (hu : u < s) :
    moment (fun x : Fin s → Fin (R+2) => ∏ i, coeff (x i).val)
      (fun x => (∑ i, (x i).val) = u)
      (fun x => (univ.filter fun i => d ≤ (x i).val).card) a ≤
    (s.choose a : ℝ) * ((∑ j : Fin (R+2), if d ≤ j.val then
      coeff j.val * (3 * (u : ℝ) / (s-u : ℝ))^j.val else 0)^a *
      weight s R u) := by
  let T := (univ : Finset (Fin s)).powersetCard a
  refine le_trans (b := ∑ S ∈ T, restrictedWeight s R u d S) (le_of_eq ?_) ?_
  · unfold moment restrictedWeight
    rw [sum_comm (s := T)]
    apply sum_congr rfl
    intro x _
    by_cases h : (∑ i, (x i).val) = u
    · simp only [h,true_and,↓reduceIte]
      unfold T
      rw [← sum_filter,selection, sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]
    · simp [h]
  · let c := (∑ j : Fin (R+2), if d ≤ j.val then
        coeff j.val * (3 * (u : ℝ) / (s-u : ℝ))^j.val else 0)^a * weight s R u
    refine le_trans (b := ∑ _S ∈ T, c) (sum_le_sum ?_) (le_of_eq ?_)
    · intro S hS
      have he := (mem_powersetCard.mp hS).2
      simpa only [he,c] using restriction_bound s R u d hu S
    · unfold T c
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

end

end CliqueSubdivisions
