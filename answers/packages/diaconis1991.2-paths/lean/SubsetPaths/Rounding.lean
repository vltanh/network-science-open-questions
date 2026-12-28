module

public import SubsetPaths.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SubsetPaths

private theorem direction {I R : Type} [Fintype I] [Fintype R]
    (S : Finset I) (a : R → I → ℝ) (hr : Fintype.card R < S.card) :
    ∃ v : I → ℝ, (∃ j ∈ S, 0 < v j) ∧
      ∀ r, ∑ i ∈ S, a r i * v i = 0 := by
  let L : (I → ℝ) →ₗ[ℝ] (R ⊕ ↥Sᶜ → ℝ) := {
    toFun v := Sum.elim (fun r => ∑ i ∈ S, a r i * v i) (fun i => v i)
    map_add' u v := by
      ext r
      cases r <;> simp [mul_add, sum_add_distrib]
    map_smul' c v := by
      ext r
      cases r <;> simp [mul_sum, mul_left_comm c] }
  have hdim : Module.finrank ℝ (R ⊕ ↥Sᶜ → ℝ) < Module.finrank ℝ (I → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum, Fintype.card_coe, card_compl]
    have := card_le_univ S
    omega
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  have hz := LinearMap.mem_ker.mp hv
  have hrow (r : R) : ∑ i ∈ S, a r i * v i = 0 := congrFun hz (.inl r)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  have hjS : j ∈ S := by
    by_contra h
    exact hj (congrFun hz (.inr ⟨j, mem_compl.mpr h⟩))
  rcases lt_or_gt_of_ne hj with h | h
  · exact ⟨-v, ⟨j, hjS, neg_pos.mpr h⟩, fun r => by
      simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, hrow, neg_zero]⟩
  exact ⟨v, ⟨j, hjS, h⟩, hrow⟩

private theorem shrink {I R : Type} [Fintype I] [Fintype R]
    (S : Finset I) (a : R → I → ℝ) (hr : Fintype.card R < S.card)
    (p : I → ℝ) (hp : ∀ i ∈ S, 0 < p i) :
    ∃ U ⊂ S, ∃ z : I → ℝ, (∀ i ∈ U, 0 < z i) ∧
      ∀ r, ∑ i ∈ U, a r i * z i = ∑ i ∈ S, a r i * p i := by
  obtain ⟨v, ⟨j, hj, hvj⟩, hv⟩ := direction S a hr
  obtain ⟨l, hl, hmax⟩ := S.exists_max_image (fun i => v i / p i) ⟨j, hj⟩
  let u := v l / p l
  have hu : 0 < u := lt_of_lt_of_le (div_pos hvj (hp j hj)) (hmax j hj)
  let z i := p i - v i / u
  have hz (i : I) (hi : i ∈ S) : 0 ≤ z i := by
    rw [show z i = p i - v i / u from rfl, sub_nonneg, div_le_iff₀ hu, mul_comm]
    exact (div_le_iff₀ (hp i hi)).mp (hmax i hi)
  have hzero : z l = 0 := by
    have hvl : v l = u * p l := by simp [u, (hp l hl).ne']
    change p l - v l / u = 0
    rw [hvl, mul_div_cancel_left₀ _ hu.ne', sub_self]
  let U := S.filter fun i => 0 < z i
  have hs : U ⊂ S := by
    refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨l, hl, ?_⟩
    simp [hzero]
  refine ⟨U, hs, z, fun i hi => (mem_filter.mp hi).2, fun r => ?_⟩
  unfold U
  rw [sum_filter_of_ne]
  · simp only [z, mul_sub, ← mul_div_assoc, sum_sub_distrib]
    simp only [div_eq_mul_inv, ← sum_mul, hv, zero_mul, sub_zero]
  intro i hi h
  exact (hz i hi).lt_of_ne (fun hz0 => h (by rw [← hz0, mul_zero]))

/-- One representative per block with controlled row sums, `thm:rounding`. -/
theorem rounding {Q E I : Type} [Fintype Q] [Fintype E] [Fintype I]
    (block : I → Q) (A : E → I → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ∀ e i, 0 ≤ A e i) (hc : ∀ i, ∑ e, A e i ≤ T)
    (S : Finset I) (p : I → ℝ) (hp : ∀ i ∈ S, 0 < p i)
    (hs : ∀ q, ∑ i ∈ S, (if block i = q then p i else 0) = 1) :
    ∃ R ⊆ S, (∀ q, (R.filter fun i => block i = q).card = 1) ∧
      ∀ e, ∑ i ∈ R, A e i ≤ (∑ i ∈ S, A e i * p i) + T := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
  have total : ∑ i ∈ S, p i = (Fintype.card Q : ℝ) := by
    have h : (∑ q, ∑ i ∈ S, if block i = q then p i else 0) = ∑ _ : Q, (1 : ℝ) :=
      sum_congr rfl fun q _ => hs q
    rw [sum_comm] at h
    simpa using h
  have hle (i : I) (hi : i ∈ S) : p i ≤ 1 := by
    have h := hs (block i)
    rw [← sum_filter] at h
    rw [← h]
    exact single_le_sum (fun j hj => (hp j (mem_filter.mp hj).1).le)
      (mem_filter.mpr ⟨hi, rfl⟩)
  have mass : ∑ i ∈ S, (1 - p i) = (S.card : ℝ) - Fintype.card Q := by
    rw [sum_sub_distrib, total]
    simp
  by_cases hsize : S.card ≤ Fintype.card Q
  · have hsreal : (S.card : ℝ) ≤ Fintype.card Q := by exact_mod_cast hsize
    have zero : ∑ i ∈ S, (1 - p i) = 0 :=
      le_antisymm (mass.le.trans (sub_nonpos.mpr hsreal))
        (sum_nonneg fun i hi => sub_nonneg.mpr (hle i hi))
    have unit (i : I) (hi : i ∈ S) : p i = 1 := by
      have h := (sum_eq_zero_iff_of_nonneg (fun j hj => sub_nonneg.mpr (hle j hj))).mp zero i hi
      linarith
    refine ⟨S, Subset.rfl, ?_, ?_⟩
    · intro q
      have h := hs q
      rw [← sum_filter, sum_congr rfl (fun i hi => unit i (mem_filter.mp hi).1)] at h
      simpa using h
    · intro e
      rw [sum_congr rfl (s₂ := S)
        (g := fun i => A e i) (f := fun i => A e i * p i)
        (fun i hi => by rw [unit i hi, mul_one])]
      exact le_add_of_nonneg_right hT
  let room (e : E) := ∑ i ∈ S, A e i * (1 - p i)
  let H := univ.filter fun e => T < room e
  have count : Fintype.card (Q ⊕ ↥H) < S.card := by
    rw [Fintype.card_sum, Fintype.card_coe]
    by_cases h : H.Nonempty
    · have ht : (H.card : ℝ) * T < T * ((S.card:ℝ) - Fintype.card Q) := by
        calc
          _ = ∑ _ ∈ H, T := by simp
          _ < ∑ e ∈ H, room e :=
            sum_lt_sum_of_nonempty h fun e he => (mem_filter.mp he).2
          _ = ∑ i ∈ S, (∑ e ∈ H, A e i) * (1 - p i) := by
            simp only [room, sum_mul]
            rw [sum_comm]
          _ ≤ ∑ i ∈ S, T * (1 - p i) := by
            refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hle i hi))
            exact (sum_le_sum_of_subset_of_nonneg (subset_univ H)
              (fun e _ _ => hA e i)).trans (hc i)
          _ = _ := by rw [← mul_sum, mass]
      by_contra! hbad
      have hreal : (S.card : ℝ) ≤ Fintype.card Q + (H.card : ℝ) := by exact_mod_cast hbad
      nlinarith [mul_le_mul_of_nonneg_right hreal hT]
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty, add_zero]
      exact lt_of_not_ge hsize
  let rows : Q ⊕ ↥H → I → ℝ := Sum.elim
    (fun q i => if block i = q then 1 else 0) (fun e => A e.val)
  obtain ⟨U, hU, z, hz, keep⟩ := shrink S rows count p hp
  have hz1 (q : Q) : ∑ i ∈ U, (if block i = q then z i else 0) = 1 := by
    simpa only [rows, Sum.elim_inl, ite_mul, one_mul, zero_mul, hs] using keep (.inl q)
  obtain ⟨R, hR, hblock, hrow⟩ := ih U hU z hz hz1
  have hsub := hR.trans hU.subset
  refine ⟨R, hsub, hblock, fun e => ?_⟩
  by_cases h : e ∈ H
  · have he : ∑ i ∈ U, A e i * z i = ∑ i ∈ S, A e i * p i := keep (.inr ⟨e, h⟩)
    rw [← he]
    exact hrow e
  have hsmall : room e ≤ T := le_of_not_gt (fun hbig => h (mem_filter.mpr ⟨mem_univ _, hbig⟩))
  simp only [room, mul_sub, mul_one, sum_sub_distrib] at hsmall
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hA e i)).trans (by linarith)

/-- Rounding length-weighted path loads in `thm:paths`. -/
theorem roundedPaths {Q E I : Type} [Fintype Q] [Fintype E] [Fintype I]
    (block : I → Q) (path : I → Finset E) (k : ℕ) (hl : ∀ i, (path i).card ≤ k)
    (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hs : ∀ q, ∑ i, (if block i = q then p i else 0) = 1) :
    ∃ R : Finset I, (∀ q, (R.filter fun i => block i = q).card = 1) ∧
      ∀ e, (∑ i ∈ R, if e ∈ path i then ((path i).card:ℝ) else 0) ≤
        (∑ i, (if e ∈ path i then ((path i).card:ℝ) else 0) * p i) + (k:ℝ)^2 := by
  let a e i := if e ∈ path i then ((path i).card : ℝ) else 0
  have hA (e : E) (i : I) : 0 ≤ a e i := by
    unfold a
    split <;> positivity
  have hc (i : I) : ∑ e, a e i ≤ (k:ℝ)^2 := by
    unfold a
    rw [← sum_filter]
    simpa [sq] using (show ((path i).card:ℝ)^2 ≤ (k:ℝ)^2 by
      exact_mod_cast Nat.pow_le_pow_left (hl i) 2)
  obtain ⟨R, _, hb, hr⟩ := rounding block a _ (sq_nonneg _) hA hc univ p (fun i _ => hp i) hs
  exact ⟨R, hb, hr⟩

end SubsetPaths
