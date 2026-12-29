module

public import RankTilt.Relocation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

def rectSet {Ω I V : Type} [Fintype Ω] (label : Ω → I → V)
    (U : Finset I) (W : I → Finset V) : Finset Ω :=
  univ.filter (fun x => ∀ i ∈ U, label x i ∈ W i)

/-- Product tests for arbitrary per-coordinate sets of admissible labels. -/
theorem rectangle {Ω I V : Type} [Fintype Ω] [Fintype V] [Nonempty V]
    (label : Ω → I → V) (w : Ω → ℝ) (K : ℝ) (U : Finset I) (W : I → Finset V)
    (h : ∀ a : I → V, (∑ x ∈ assigned label U a, w x) ≤ K^U.card) :
    (∑ x ∈ rectSet label U W, w x) ≤
      ∏ i ∈ U, K * (W i).card := by
  let y := fun i v => if v ∈ W i then (1:ℝ) else 0
  have hy (i : I) (v : V) : 0 ≤ y i v := by unfold y; split <;> norm_num
  have hsum (i : I) : (∑ v, y i v) = (W i).card := by
    unfold y
    rw [sum_boole, show univ.filter (fun v => v ∈ W i) = W i by ext; simp]
  have hprod := squarefree label w y K U hy h
  simp_rw [hsum] at hprod
  rw [rectSet, sum_filter]
  convert hprod using 1
  refine sum_congr rfl (fun x _ => ?_)
  unfold y
  rw [prod_boole, mul_ite, mul_one, mul_zero]

/-- Prescribing labels at ranks and ranks at labels have the same probability bound. -/
theorem inversePins {I V : Type} [Fintype I] [Fintype V]
    (w : (I ≃ V) → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, w π) ≤ K^U.card)
    (J : Finset V) (a : V → I) :
    (∑ π ∈ assigned (fun σ : I ≃ V => σ.symm) J a, w π) ≤ K^J.card := by
  rcases (assigned (fun σ : I ≃ V => σ.symm) J a).eq_empty_or_nonempty with hem | ⟨τ,hτ⟩
  · rw [hem, sum_empty]
    positivity
  simp only [assigned, mem_filter, mem_univ, true_and] at hτ
  have he : assigned (fun σ : I ≃ V => σ.symm) J a =
      assigned (fun σ : I ≃ V => σ) (J.image τ.symm) τ := by
    ext π
    simp only [assigned, mem_filter, mem_univ, true_and]
    constructor
    · intro hx i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      rw [Equiv.apply_symm_apply, hτ v hv, ← hx v hv, Equiv.apply_symm_apply]
    · intro hx v hv
      rw [← hτ v hv, Equiv.symm_apply_eq, hx _ (mem_image_of_mem _ hv), Equiv.apply_symm_apply]
  rw [he]
  have hh := h (J.image τ.symm) τ
  rwa [card_image_of_injective J τ.symm.injective] at hh

/-- Pinning exterior labels and requesting additional live sites. -/
theorem liveBound {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    (w : (I ≃ V) → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, w π) ≤ K^U.card)
    (T : Finset I) (J B : Finset V) (a : V → I) (hj : Disjoint J B) :
    (∑ π ∈ livePinned T J B a, w π) ≤ K^J.card * (T.card * K)^B.card := by
  let W := fun v => if v ∈ J then {a v} else T
  have hl (v : V) (hv : v ∈ J) : W v = {a v} := by simp [W,hv]
  have hr (v : V) (hv : v ∈ B) : W v = T := by
    simp [W, disjoint_right.mp hj hv]
  have he : livePinned T J B a =
      rectSet (fun π : I ≃ V => π.symm) (J ∪ B) W := by
    ext π
    simp only [livePinned, rectSet, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hx,hy⟩ i hi
      rcases mem_union.mp hi with h₁ | h₂
      · rw [hl i h₁, mem_singleton]
        exact hx i h₁
      · rw [hr i h₂]
        exact hy i h₂
    · intro hh
      constructor
      · intro i hi
        simpa only [hl i hi, mem_singleton] using hh i (mem_union_left _ hi)
      · intro i hi
        simpa only [hr i hi] using hh i (mem_union_right _ hi)
  rw [he]
  refine (rectangle (fun σ : I ≃ V => σ.symm) w K (J ∪ B) W
    (inversePins w K hk h _)).trans ?_
  rw [prod_union hj]
  have hp : (∏ v ∈ J, K * (W v).card) = K^J.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [hl i hi]
  have hq : (∏ v ∈ B, K * (W v).card) = (T.card*K)^B.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [hr i hi, mul_comm]
  rw [hp,hq]

/-- A finite union bound with an arbitrary nonnegative weight. -/
theorem unionWeight {Ω I : Type} (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (A : Finset Ω) (U : Finset I) (B : I → Finset Ω)
    (h : ∀ x ∈ A, ∃ i ∈ U, x ∈ B i) :
    ∑ x ∈ A, w x ≤ ∑ i ∈ U, ∑ x ∈ B i, w x := by
  calc
    _ ≤ ∑ x ∈ A, ∑ i ∈ U, if x ∈ B i then w x else 0 := by
      refine sum_le_sum (fun x hx => ?_)
      obtain ⟨i,hi,hx'⟩ := h x hx
      refine le_trans ?_ (single_le_sum (f := fun j => if x ∈ B j then w x else 0)
        (fun j _ => by split; exact hw x; exact le_rfl) hi)
      simp [hx']
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum (fun i _ => ?_)
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) (fun x _ _ => hw x)

private theorem starLeaf {I V : Type} [Fintype I] [Fintype V] [Nonempty V]
    (w : (I ≃ V) → ℝ) (K : ℝ)
    (h : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, w π) ≤ K^U.card)
    (H : V → Finset V) (i : I) (v : V) (U : Finset I) (hi : i ∉ U) :
    (∑ π ∈ univ.filter (fun π : I ≃ V => π i = v ∧ ∀ j ∈ U, π j ∈ H v), w π) ≤
      K * ((H v).card * K)^U.card := by
  let W := fun j => if j = i then {v} else H v
  have hu (j : I) (hj : j ∈ U) : W j = H v := by
    have hji : j ≠ i := fun he => hi (he ▸ hj)
    simp [W,hji]
  have he : univ.filter (fun π : I ≃ V => π i = v ∧ ∀ j ∈ U, π j ∈ H v) =
      rectSet (fun σ : I ≃ V => σ) (insert i U) W := by
    ext π
    simp only [rectSet, mem_filter, mem_univ, true_and, forall_mem_insert]
    rw [show W i = {v} by simp [W], mem_singleton]
    exact and_congr_right (fun _ => forall_congr' fun j =>
      forall_congr' fun hj => by rw [hu j hj])
  rw [he]
  refine (rectangle (fun σ : I ≃ V => σ) w K (insert i U) W (h _)).trans ?_
  have hp : (∏ j ∈ U, K * (W j).card) = ((H v).card*K)^U.card := by
    rw [← prod_const]
    exact prod_congr rfl fun j hj => by rw [hu j hj, mul_comm]
  rw [prod_insert hi, hp]
  simp [W]

private theorem starCentre {I V : Type} [Fintype I] [Fintype V] [Nonempty V]
    (w : (I ≃ V) → ℝ) (K : ℝ) (hw : ∀ π, 0 ≤ w π) (hk : 0 ≤ K)
    (h : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, w π) ≤ K^U.card)
    (T : Finset I) (H : V → Finset V) (D k : ℕ) (hD : ∀ v, (H v).card ≤ D) (i : I) :
    (∑ π ∈ univ.filter (fun π : I ≃ V =>
      k ≤ ((T.erase i).filter fun j => π j ∈ H (π i)).card), w π) ≤
      (2:ℝ)^T.card * (Fintype.card V * K) * (D*K)^k := by
  let P := powersetCard k (T.erase i)
  let A := fun (U : Finset I) (v : V) =>
    univ.filter (fun π : I ≃ V => π i = v ∧ ∀ j ∈ U, π j ∈ H v)
  let I₀ := P ×ˢ (univ : Finset V)
  have hc : P.card ≤ 2^T.card := by
    rw [← card_powerset]
    exact card_le_card (fun U hU =>
      mem_powerset.mpr ((mem_powersetCard.mp hU).1.trans (erase_subset i T)))
  refine (unionWeight w hw _ I₀ (fun p => A p.1 p.2) ?_).trans ?_
  · intro π hπ
    obtain ⟨U,hu,he⟩ := exists_subset_card_eq (mem_filter.mp hπ).2
    have hU : U ∈ P := mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _), he⟩
    exact ⟨(U,π i), mem_product.mpr ⟨hU,mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, fun j hj => (mem_filter.mp (hu hj)).2⟩⟩
  calc
    _ ≤ ∑ _ ∈ I₀, K * (D*K)^k := by
      refine sum_le_sum (fun p hp => ?_)
      obtain ⟨hsub,he⟩ := mem_powersetCard.mp (mem_product.mp hp).1
      have hi : i ∉ p.1 := fun hi => notMem_erase _ _ (hsub hi)
      refine (starLeaf w K h H i p.2 p.1 hi).trans ?_
      rw [he]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD p.2)) hk) _) hk
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_product, card_univ, Nat.cast_mul]
      have hc' : (P.card:ℝ) ≤ (2:ℝ)^T.card := by exact_mod_cast hc
      have hnonneg : 0 ≤ (Fintype.card V:ℝ) * (K * (D*K)^k) := by positivity
      linarith [mul_le_mul_of_nonneg_right hc' hnonneg]

/-- A union bound for high live degree using only the individual prescribed-rank bounds. -/
theorem starBound {I V : Type} [Fintype I] [Fintype V] [Nonempty V]
    (w : (I ≃ V) → ℝ) (K : ℝ) (hw : ∀ π, 0 ≤ w π) (hk : 0 ≤ K)
    (h : ∀ (U : Finset I) (a : I → V),
      (∑ π ∈ assigned (fun σ : I ≃ V => σ) U a, w π) ≤ K^U.card)
    (T : Finset I) (H : V → Finset V) (D k : ℕ) (hD : ∀ v, (H v).card ≤ D) :
    (∑ π ∈ star T H k, w π) ≤
      T.card * (2:ℝ)^T.card * (Fintype.card V * K) * (D*K)^k := by
  let A := fun i => univ.filter (fun π : I ≃ V =>
    k ≤ ((T.erase i).filter fun j => π j ∈ H (π i)).card)
  refine (unionWeight w hw _ T A ?_).trans ?_
  · intro π hπ
    simp only [star, mem_filter, true_and, mem_univ] at hπ
    obtain ⟨i,hi,hh⟩ := hπ
    exact ⟨i,hi, mem_filter.mpr ⟨mem_univ _,hh⟩⟩
  have hb := sum_le_sum (s := T) (fun i _ => starCentre w K hw hk h T H D k hD i)
  rw [sum_const, nsmul_eq_mul] at hb
  exact hb.trans_eq (by ring)

end RankTilt
