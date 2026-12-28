module

public import GibbsGrid.Test

@[expose] public section
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section

namespace GibbsGrid



/-- Binomial multiplicities at least double along the band. See `lem:double`. -/
theorem doubleCount (N j : ℕ) (hj : 3*(j+1) ≤ N) :
    2 * N.choose j ≤ N.choose (j+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
  rw [Nat.choose_succ_right_eq]
  have hu : 2*(j+1) ≤ N-j := by omega
  calc
    _ = N.choose j * (2*(j+1)) := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu

/-- Lowering a gap without crossing a threshold preserves the strict answer. See `lem:preserve`. -/
theorem preserve (a b t : ℝ) (hab : a ≤ b) (ht : ¬ (a < t ∧ t ≤ b)) :
    a < t ↔ b < t := by
  constructor
  · exact fun h => lt_of_not_ge (fun g => ht ⟨h, g⟩)
  · exact fun h => hab.trans_lt h

/-- Moving to a less numerous level multiplies its contribution by the ratio. See `lem:shift`. -/
theorem shift (A B c : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hc : 0 < c) :
    B * Real.exp (-(Real.log A + Real.log c)) =
      (B/A) * (1/c) := by
  rw [Real.exp_neg, Real.exp_add, Real.exp_log ha, Real.exp_log hc]
  field_simp

/-- Sum a common contribution from a set of levels. See `lem:sum`. -/
theorem amplification {V : Type} [Fintype V] (s : Finset V) (p : V → ℝ)
    (a : ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∀ i ∈ s, a ≤ p i) :
    (s.card : ℝ) * a ≤ ∑ i, p i := by
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := s) hp)
  simpa [nsmul_eq_mul] using (sum_le_sum hs)

/-- Iteration bounds the multiplicity ratio by the offset. See `lem:growth`. -/
theorem growth (N i j : ℕ) (hij : i ≤ j) (hj : 3*j ≤ N) :
    2^(j-i) * N.choose i ≤ N.choose j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [Nat.sub_add_comm hij, pow_succ]
    calc
      _ = 2 * (2^(j-i) * N.choose i) := by ring
      _ ≤ 2 * N.choose j := Nat.mul_le_mul_left _ (ih (by omega))
      _ ≤ _ := doubleCount N j hj

/-- The rank among thresholds determines every strict answer. See `lem:code`. -/
theorem volumeCode (Q : Finset ℝ) (a b : ℝ)
    (h : (Q.filter (· ≤ a)).card = (Q.filter (· ≤ b)).card) :
    ∀ t ∈ Q, a < t ↔ b < t := by
  suffices aux : ∀ x y : ℝ, x ≤ y →
      (Q.filter (· ≤ x)).card = (Q.filter (· ≤ y)).card →
      ∀ t ∈ Q, x < t ↔ y < t by
    rcases le_total a b with h₁ | h₁
    · exact aux a b h₁ h
    · exact fun t ht => (aux b a h₁ h.symm t ht).symm
  intro x y hxy he t ht
  apply preserve _ _ _ hxy
  rintro ⟨h₁, h₂⟩
  have hsub : Q.filter (· ≤ x) ⊆ Q.filter (· ≤ y) := by
    intro u hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.trans hxy⟩
  have hu : t ∈ Q.filter (· ≤ y) := mem_filter.mpr ⟨ht, h₂⟩
  rw [← eq_of_subset_of_card_le hsub he.ge] at hu
  exact h₁.not_ge (mem_filter.mp hu).2

/-- At most r positions in each cell have offset below r. See `lem:offsets`. -/
theorem offsets (B : Finset ℕ) (q r : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ j ∈ B, f j ≤ q) (hg : ∀ j ∈ B, g (f j) ≤ j) :
    B.card ≤ (q+1)*r + (B.filter (fun j => r ≤ j-g (f j))).card := by
  let small := B.filter (fun j => j-g (f j) < r)
  have h : small.card ≤ ((range (q+1)) ×ˢ (range r)).card := by
    apply card_le_card_of_injOn (fun j => (f j, j-g (f j)))
    · intro j hj
      obtain ⟨h₁, h₂⟩ := mem_filter.mp (show j ∈ small from hj)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (hf j h₁)), mem_range.mpr h₂⟩
    · intro i hi j hj he
      have h₁ := hg i (mem_filter.mp (show i ∈ small from hi)).1
      have h₂ := hg j (mem_filter.mp (show j ∈ small from hj)).1
      obtain ⟨h₃, h₄⟩ := Prod.mk.inj he
      rw [h₃] at h₁ h₄
      omega
  rw [card_product, card_range, card_range] at h
  have ht := card_filter_add_card_filter_not (s := B) (fun j => j-g (f j) < r)
  simp only [not_lt] at ht
  exact ht.ge.trans (Nat.add_le_add_right h _)

/-- A finite list of thresholds admits indistinguishable gaps with large band mass. See `thm:obstruction`. -/
theorem obstruction (N : ℕ) (B : Finset ℕ) (Q : Finset ℝ) (c : ℝ) (r : ℕ)
    (hb : ∀ j ∈ B, 3*j ≤ N) (hc : 0 < c) :
    let d := fun j => Real.log (N.choose j) + Real.log c
    ∃ d' : ℕ → ℝ, (∀ j ∈ B, d' j ∈ B.image d ∧ ∀ t ∈ Q, d j < t ↔ d' j < t) ∧
      ((B.card - (Q.card+1)*r : ℕ) : ℝ) * ((2:ℝ)^r * (1/c)) ≤
        ∑ j ∈ B, (N.choose j : ℝ) * Real.exp (-d' j) := by
  intro d
  let f := fun j => (Q.filter (· ≤ d j)).card
  let cell := fun i => B.filter fun j => f j = i
  let g := fun i => if h : (cell i).Nonempty then (cell i).min' h else 0
  have hmem (j : ℕ) (hj : j ∈ B) : j ∈ cell (f j) := mem_filter.mpr ⟨hj, rfl⟩
  have hg (j : ℕ) (hj : j ∈ B) : g (f j) ≤ j := by
    unfold g
    rw [dite_eq_left (show (cell (f j)).Nonempty from ⟨j, hmem j hj⟩)]
    exact min'_le _ _ (hmem j hj)
  let d' := fun j => d (g (f j))
  refine ⟨d', ?_, ?_⟩
  · intro j hj
    have hi : g (f j) ∈ cell (f j) := by
      unfold g
      rw [dite_eq_left (show (cell (f j)).Nonempty from ⟨j, hmem j hj⟩)]
      exact min'_mem _ _
    have hh := mem_filter.mp hi
    exact ⟨mem_image_of_mem _ hh.1, volumeCode Q (d j) (d' j) hh.2.symm⟩
  · let A := B.filter (fun j => r ≤ j-g (f j))
    let p := fun j => (N.choose j : ℝ) * Real.exp (-d' j)
    have hp : ∀ j, 0 ≤ p j := fun j => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    have h₀ := offsets B Q.card r f g (fun j _ => card_filter_le _ _) hg
    have h₁ : B.card - (Q.card+1)*r ≤ A.card := by unfold A; omega
    have hs (j : ℕ) (hj : j ∈ A) : (2:ℝ)^r * (1/c) ≤ p j := by
      obtain ⟨hj', hr⟩ := mem_filter.mp hj
      have hN := hb j hj'
      have hi := hg j hj'
      have hu : 2^r * N.choose (g (f j)) ≤ N.choose j :=
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num : 0 < 2) hr)).trans
          (growth N _ _ hi hN)
      have hpos : 0 < (N.choose (g (f j)) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hpos' : 0 < (N.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      unfold p d' d
      rw [shift _ _ _ hpos hpos' hc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ hpos]
      exact_mod_cast hu
    have ha := amplification (univ : Finset A) (fun j => p j.val) ((2:ℝ)^r*(1/c))
      (fun j => hp j.val) (fun j _ => hs j.val j.property)
    have hh : (A.card : ℝ) * ((2:ℝ)^r * (1/c)) ≤ ∑ j ∈ A, p j := by
      rw [← sum_attach]
      simpa using ha
    calc
      _ ≤ (A.card : ℝ) * ((2:ℝ)^r * (1/c)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (by positivity)
      _ ≤ ∑ j ∈ A, p j := hh
      _ ≤ ∑ j ∈ B, p j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hp j)

end GibbsGrid
