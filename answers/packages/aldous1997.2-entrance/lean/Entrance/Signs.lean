module

public import Entrance.Marked

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Signs

variable {n : ℕ}

abbrev Mask (n : ℕ) := Fin n → Bool

def value (w : Fin n → ℝ) (σ : Mask n) (i : Fin n) := if σ i then w i else -w i

private def flip (i : Fin n) (σ : Mask n) := fun j => if j = i then !(σ j) else σ j

private def toggle (i : Fin n) : Equiv.Perm (Mask n) where
  toFun := flip i
  invFun := flip i
  left_inv := by intro σ; funext j; by_cases h : j = i <;> simp [flip, h]
  right_inv := by intro σ; funext j; by_cases h : j = i <;> simp [flip, h]

private def prefixes (r : Fin n → ℝ) (S : Finset (Fin n)) :=
  S.powerset.filter fun A => ∀ i ∈ A, ∀ j ∈ S, r j ≤ r i → j ∈ A

private theorem full (r : Fin n → ℝ) (S : Finset (Fin n)) : S ∈ prefixes r S :=
  mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, fun _ _ _ hj _ => hj⟩

private def topSum (r b : Fin n → ℝ) (S : Finset (Fin n)) :=
  ((prefixes r S).image (fun A => ∑ i ∈ A, b i)).max'
    ⟨_, mem_image_of_mem _ (full r S)⟩

private theorem le_top {r : Fin n → ℝ} {S A : Finset (Fin n)} (b : Fin n → ℝ)
    (ha : A ∈ prefixes r S) : (∑ i ∈ A, b i) ≤ topSum r b S :=
  le_max' _ _ (mem_image_of_mem (fun A => ∑ i ∈ A, b i) ha)

private theorem top_eq (r b : Fin n → ℝ) (S : Finset (Fin n)) :
    ∃ A ∈ prefixes r S, (∑ i ∈ A, b i) = topSum r b S :=
  mem_image.mp (max'_mem _ _)

private theorem top_congr {b c : Fin n → ℝ} {S : Finset (Fin n)} (r : Fin n → ℝ)
    (he : ∀ i ∈ S, b i = c i) : topSum r b S = topSum r c S := by
  obtain ⟨A, ha, heA⟩ := top_eq r b S
  obtain ⟨B, hb, heB⟩ := top_eq r c S
  apply le_antisymm
  · rw [← heA]
    refine le_trans (le_of_eq ?_) (le_top c ha)
    exact sum_congr rfl fun i hi => he i (mem_powerset.mp (mem_filter.mp ha).1 hi)
  · rw [← heB]
    refine le_trans (le_of_eq ?_) (le_top b hb)
    exact sum_congr rfl fun i hi => (he i (mem_powerset.mp (mem_filter.mp hb).1 hi)).symm

private theorem remove_last {r : Fin n → ℝ} {S : Finset (Fin n)} {i : Fin n}
    (h : ∀ j ∈ S, r j ≤ r i) (b : Fin n → ℝ) :
    topSum r b S = (∑ j ∈ S, b j) ∨ topSum r b S ≤ topSum r b (S.erase i) := by
  obtain ⟨A, ha, he⟩ := top_eq r b S
  obtain ⟨hA, hpre⟩ := mem_filter.mp ha
  have hAS := mem_powerset.mp hA
  by_cases hi : i ∈ A
  · have h' : S ⊆ A := fun j hj => hpre i hi j hj (h j hj)
    rw [Subset.antisymm hAS h'] at he
    exact Or.inl he.symm
  · right
    rw [← he]
    refine le_top b (mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩)
    · intro j hj
      exact mem_erase.mpr ⟨fun heq => hi (heq ▸ hj), hAS hj⟩
    · exact fun k hk j hj => hpre k hk j (erase_subset _ _ hj)

private def potential (r b : Fin n → ℝ) (S : Finset (Fin n)) :=
  (topSum r b S - ∑ i ∈ S, b i)^2 + (∑ i ∈ S, b i)^2

private theorem potential_step {r : Fin n → ℝ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) (h : ∀ j ∈ S, r j ≤ r i) (b : Fin n → ℝ) :
    potential r b S ≤ (topSum r b (S.erase i) - ((∑ j ∈ S.erase i, b j) + b i))^2 +
      ((∑ j ∈ S.erase i, b j) + b i)^2 := by
  rw [sum_erase_add _ _ hi, potential]
  refine add_le_add_left ?_ _
  rcases remove_last h b with he | hl
  · rw [he, sub_self, zero_pow (by decide)]
    exact sq_nonneg _
  · exact pow_le_pow_left₀ (sub_nonneg.mpr (le_top b (full _ _))) (sub_le_sub_right hl _) _

private theorem paired {r : Fin n → ℝ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) (h : ∀ j ∈ S, r j ≤ r i) (w : Fin n → ℝ) (σ : Mask n) :
    potential r (value w σ) S + potential r (value w (toggle i σ)) S ≤
      2 * potential r (value w σ) (S.erase i) + 4 * (w i)^2 := by
  have he : ∀ j ∈ S.erase i, value w (toggle i σ) j = value w σ j := by
    intro j hj
    simp [value, toggle, flip, (mem_erase.mp hj).1]
  have hn : value w (toggle i σ) i = -value w σ i := by
    cases hσ : σ i <;> simp [value, toggle, flip, hσ]
  have hs : (value w σ i)^2 = (w i)^2 := by simp [value]
  refine (add_le_add (potential_step hi h _) (potential_step hi h _)).trans ?_
  rw [top_congr r he, sum_congr rfl he, hn, potential, ← hs]
  exact le_of_eq (by ring)

private theorem expected (w r : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ σ : Mask n, potential r (value w σ) S) ≤
      2 * (Fintype.card (Mask n) : ℝ) * ∑ i ∈ S, (w i)^2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · subst S
      have hz : ∀ b, topSum r b ∅ = 0 := by
        intro b
        obtain ⟨A, ha, hh⟩ := top_eq r b ∅
        have : A = ∅ := by simpa using mem_powerset.mp (mem_filter.mp ha).1
        simpa [this] using hh.symm
      simp [potential, hz]
    obtain ⟨i, hi, hm⟩ := exists_max_image S r hne
    have h := sum_le_sum (s := univ) (fun σ _ => paired hi hm w σ)
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp (toggle i)
      (fun σ => potential r (value w σ) S), ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
    rw [← sum_erase_add S (fun j => (w j)^2) hi]
    linarith only [h, ih _ (erase_ssubset hi)]

private theorem prefix_square {r b : Fin n → ℝ} {S A : Finset (Fin n)}
    (ha : A ∈ prefixes r S) (h : 0 ≤ ∑ i ∈ A, b i) :
    (∑ i ∈ A, b i)^2 ≤ 2 * potential r b S := by
  have hle := pow_le_pow_left₀ h (le_top b ha) 2
  unfold potential
  linarith only [hle, sq_nonneg (topSum r b S - 2 * ∑ i ∈ S, b i)]

private theorem prefix_bound (w : Fin n → ℝ) {r : Fin n → ℝ} {S A : Finset (Fin n)}
    (ha : A ∈ prefixes r S) (σ : Mask n) :
    (∑ i ∈ A, value w σ i)^2 ≤ 2 * potential r (value w σ) S +
      2 * potential r (value (-w) σ) S := by
  have hp : ∀ b, 0 ≤ 2 * potential r b S := fun b => by unfold potential; positivity
  rcases le_total 0 (∑ i ∈ A, value w σ i) with h | h
  · exact (prefix_square ha h).trans (le_add_of_nonneg_right (hp _))
  · have he : (∑ i ∈ A, value (-w) σ i) = -(∑ i ∈ A, value w σ i) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      unfold value
      simp only [Pi.neg_apply]
      split <;> ring
    have hb := prefix_square (b := value (-w) σ) ha (he.symm ▸ neg_nonneg.mpr h)
    rw [he, neg_sq] at hb
    exact hb.trans (le_add_of_nonneg_left (hp _))

end Signs

open Signs

/-- Uniform second moment of a signed prefix chosen after seeing the signs.
See `lem:clock-estimate`. -/
theorem signMaximum (n : ℕ) (w rank : Fin n → ℝ)
    (U : (Fin n → Bool) → Finset (Fin n))
    (hU : ∀ σ, ∀ i ∈ U σ, ∀ j, rank j ≤ rank i → j ∈ U σ) :
    (∑ σ : Fin n → Bool, (∑ i ∈ U σ, if σ i then w i else -w i)^2) ≤
      8 * (Fintype.card (Fin n → Bool) : ℝ) * ∑ i, (w i)^2 := by
  have hu : ∀ σ, U σ ∈ prefixes rank univ := fun σ =>
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      fun i hi j _ => hU σ i hi j⟩
  refine (sum_le_sum (s := univ) (fun σ _ => prefix_bound w (hu σ) σ)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hn := expected (-w) rank univ
  simp only [Pi.neg_apply, neg_sq] at hn
  linarith only [hn, expected w rank univ]

end Entrance
