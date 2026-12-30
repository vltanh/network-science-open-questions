module

public import CutPrice.Prefix

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutPrice


variable {E : Type} [DecidableEq E]

omit [DecidableEq E] in
private lemma atLeast {c : E → ℕ} {A : Finset E} (pos : ∀ i ∈ A, 0 < c i) :
    A.card ≤ spend c A := by
  simpa [spend] using (sum_le_sum (s := A) (f := fun _ => (1:ℕ)) (g := c)
    (fun i hi => show 1 ≤ c i from pos i hi))

private lemma deficit {c : E → ℕ} {R K : ℕ} {A C : Finset E} (pos : ∀ i ∈ C, 0 < c i)
    (surv : Survives c R C K) (ac : A ⊆ C) (small : (C \ A).card < K) :
    K + R ≤ (C \ A).card + spend c A := by
  have empty := surv ∅ (empty_subset C) (by simp [spend])
  rw [sdiff_empty] at empty
  have card := card_sdiff_add_card_eq_card ac
  obtain ⟨B,ba,hb⟩ := exists_subset_card_eq
    (show C.card - K + 1 ≤ A.card by omega)
  have bc := ba.trans ac
  have ex : R < spend c B := by
    by_contra! h
    have ct := card_sdiff_add_card_eq_card bc
    have := surv B bc h
    omega
  have count := atLeast (c := c) (A := A \ B) fun i hi => pos i (ac (mem_sdiff.mp hi).1)
  have share : spend c (A \ B) + spend c B = spend c A := sum_sdiff ba
  have cb := card_sdiff_add_card_eq_card ba
  omega

/-- Two linear guarantees from the residual and the cardinality of the cut. See `thm:bound`. -/
theorem bound {E : Type} [DecidableEq E] {c : E → ℕ} {R K u : ℕ}
    {C : Finset E} (pos : ∀ i ∈ C, 0 < c i)
    (surv : Survives c R C K) (size : K + u ≤ C.card)
    (x : ℚ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    min (x * K) ((K : ℚ) - x * ((R : ℚ) - u)) ≤ score c R x C := by
  let A := C.filter fun i => x * c i < 1
  have ac : A ⊆ C := filter_subset _ _
  have low : ∀ i ∈ A, x * c i ≤ 1 := fun i hi => (mem_filter.mp hi).2.le
  have high : ∀ i ∈ C \ A, 1 ≤ x * c i := by
    intro i hi
    obtain ⟨ic,na⟩ := mem_sdiff.mp hi
    exact le_of_not_gt (fun h => na (mem_filter.mpr ⟨ic,h⟩))
  rw [decompose c R x ac low high]
  rcases lt_or_ge (C \ A).card K with small | big
  · have defic : (K:ℚ) + R ≤ (C \ A).card + (spend c A : ℚ) := by
      exact_mod_cast deficit pos surv ac small
    apply (min_le_left _ _).trans
    linarith [mul_le_mul_of_nonneg_left defic hx,
      mul_le_of_le_one_left (Nat.cast_nonneg (α := ℚ) (C \ A).card) hu]
  · have charge := atLeast (c := c) (A := A) fun i hi => pos i (ac hi)
    have card := card_sdiff_add_card_eq_card ac
    have tot : (K:ℚ) + u ≤ (C \ A).card + (spend c A : ℚ) := by
      exact_mod_cast (show K + u ≤ (C \ A).card + spend c A by omega)
    have gap : (K : ℚ) ≤ (C \ A).card := by exact_mod_cast big
    apply (min_le_right _ _).trans
    linarith [mul_le_mul_of_nonneg_left tot hx, mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr hu)]

private lemma equalize {K R u : ℕ} (k : 0 < K) (ur : u ≤ R) :
    0 ≤ price K R u ∧ price K R u ≤ 1 ∧
    price K R u * K = (K : ℚ) - price K R u * ((R : ℚ) - u) := by
  have kp : (0:ℚ) < K := by exact_mod_cast k
  have r : (u:ℚ) ≤ R := by exact_mod_cast ur
  have den : (0 : ℚ) < (K : ℚ) + R - u := by linarith
  unfold price
  refine ⟨div_nonneg kp.le den.le, (div_le_iff₀ den).mpr (by linarith),?_⟩
  field_simp
  ring

/-- One price certifies the stated bound simultaneously on the entire family. See `thm:common`. -/
theorem common {E : Type} [DecidableEq E] {c : E → ℕ} {R K u : ℕ}
    {D : Finset (Finset E)} (k : 0 < K) (ur : u ≤ R)
    (pos : ∀ C ∈ D, ∀ i ∈ C, 0 < c i)
    (surv : ∀ C ∈ D, Survives c R C K) (size : ∀ C ∈ D, K + u ≤ C.card) :
    Certifies c R D (price K R u) (guarantee K R u) := by
  intro C hc
  obtain ⟨lo,hi,eq⟩ := equalize k ur
  have h := bound (pos C hc) (surv C hc) (size C hc) _ lo hi
  rw [← eq, min_self] at h
  exact h

/-- Matching upper bound from a cheap cut and a cut with few affordable arcs. See `thm:sharp`. -/
theorem sharp {E : Type} [DecidableEq E] {c : E → ℕ} {R K u : ℕ}
    {D : Finset (Finset E)} (k : 0 < K) (ur : u ≤ R)
    {A B T : Finset E} (a : A ∈ D) (b : B ∈ D)
    (ca : spend c A = R + K) (tb : T ⊆ B) (ct : spend c T = u)
    (bt : (B \ T).card = K)
    {x z : ℚ} (h : Certifies c R D x z) :
    z ≤ guarantee K R u := by
  obtain ⟨_,_,eq⟩ := equalize k ur
  unfold guarantee
  rcases le_total x (price K R u) with lo | hi
  · have q := estimate c R x (Subset.refl A)
    rw [ca, Nat.cast_add,card_sdiff_of_subset (Subset.refl A),Nat.sub_self,Nat.cast_zero] at q
    linarith [h A a,mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α := ℚ) K)]
  · have q := estimate c R x tb
    rw [ct,bt] at q
    have r : (u:ℚ) ≤ R := by exact_mod_cast ur
    linarith [h B b,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr r)]

end CutPrice
