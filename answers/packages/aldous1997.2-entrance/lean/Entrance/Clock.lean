module

public import Entrance.Tails

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

variable {n : ℕ} {x : Fin n → ℝ} {q s : ℝ} {a : Fin n → ℝ}

/-- The exploration process is bounded below on each bounded time interval. -/
theorem crossing_isLUB (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) {u : ℝ} (hu : 0 ≤ u) :
    IsLUB ((fun w => -exploration x q a w) '' Set.Icc 0 u) (crossing x q a u) := by
  apply isLUB_csSup
  · exact ⟨_, 0, ⟨le_rfl, hu⟩, rfl⟩
  · refine ⟨q*u, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hwk : 0 ≤ work (fun i => q*x i) a w :=
      sum_nonneg fun i _ => mul_nonneg hq.le (hx i)
    unfold exploration
    linarith [mul_le_mul_of_nonneg_left hw.2 hq.le]

private theorem stop_isLeast (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hs : 0 < s) :
    IsLeast {w : ℝ | 0 ≤ w ∧ exploration x q a w ≤ -s} (stopTime x q s a) := by
  let y := fun i => q*x i
  obtain ⟨k, hk, he, hl⟩ := queueIdentity _ y a s q
    (fun i => mul_nonneg hq.le (hx i)) hs.le hq
  have hfix : ∀ j, k ≤ j → horizon y a s q j = horizon y a s q k := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j _ hi =>
      rw [horizon, hi, div_eq_iff hq.ne']
      linarith
  have h := hfix (n+1) (by simpa only [Fintype.card_fin] using hk)
  change IsLeast _ (horizon y a s q (n+1))
  rw [h]
  exact hl

/-- Before the first crossing, each value of the negative path is bounded
by an endpoint value below the level, including left limits at arrivals. -/
private theorem endpoint (hx : ∀ i, 0 ≤ x i) (hq : 0 < q)
    (htie : avoidsEnds x q s a) {u w : ℝ} (hw : w ∈ Set.Icc 0 u)
    (hpre : ∀ v ∈ Set.Icc (0:ℝ) u, -s < exploration x q a v) :
    ∃ z ∈ insert u (univ.image a), w ≤ z ∧ q*z - work (fun i => q*x i) a w < s := by
  let y := fun i => q*x i
  let d := (s + work y a w)/q
  have hwd : w < d := by
    apply (lt_div_iff₀ hq).2
    have h : -s < work y a w - q*w := hpre w hw
    linarith
  rcases lt_or_ge u d with hud | hdu
  · refine ⟨u, mem_insert_self _ _, hw.2, ?_⟩
    have h : u*q < s + work y a w := (lt_div_iff₀ hq).1 hud
    change q*u - work y a w < s
    linarith
  have hnew : ¬marked a d ⊆ marked a w := by
    intro hsub
    have hm : work y a d ≤ work y a w :=
      sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg hq.le (hx i)
    have he : d*q = s + work y a w := div_mul_cancel₀ _ hq.ne'
    have hp : -s < work y a d - q*d := hpre d ⟨hw.1.trans hwd.le, hdu⟩
    linarith
  obtain ⟨i, hid, hiw⟩ := Finset.not_subset.mp hnew
  have ht : a i < d := lt_of_le_of_ne (mem_filter.mp hid).2 (htie i (marked a w))
  have hw' : w ≤ a i :=
    (lt_of_not_ge fun hh => hiw (mem_filter.mpr ⟨mem_univ _, hh⟩)).le
  refine ⟨a i, mem_insert_of_mem (mem_image_of_mem a (mem_univ i)), hw', ?_⟩
  have h : a i*q < s + work y a w := (lt_div_iff₀ hq).1 ht
  change q*a i - work y a w < s
  linarith

private theorem strict_before (hx : ∀ i, 0 ≤ x i) (hq : 0 < q)
    (htie : avoidsEnds x q s a) {u : ℝ} (hu : 0 ≤ u)
    (hpre : ∀ v ∈ Set.Icc (0:ℝ) u, -s < exploration x q a v) :
    crossing x q a u < s := by
  let E := insert u (univ.image a) ×ˢ (univ : Finset (Finset (Fin n)))
  let H := (E.image (fun z => q*z.1 - ∑ i ∈ z.2, q*x i)).filter (· < s)
  have hb : ∀ w ∈ Set.Icc (0:ℝ) u, ∃ b ∈ H, -exploration x q a w ≤ b := by
    intro w hw
    obtain ⟨z, hz, hwz, ht⟩ := endpoint hx hq htie hw hpre
    refine ⟨q*z - work (fun i => q*x i) a w, mem_filter.mpr ⟨?_, ht⟩, ?_⟩
    · exact mem_image.mpr ⟨(z, marked a w), mem_product.mpr ⟨hz, mem_univ _⟩, rfl⟩
    · unfold exploration
      linarith [mul_le_mul_of_nonneg_left hwz hq.le]
  obtain ⟨v, hv, _⟩ := hb 0 ⟨le_rfl, hu⟩
  have hn : H.Nonempty := ⟨v, hv⟩
  refine lt_of_le_of_lt (b := H.max' hn) ?_ (mem_filter.mp (H.max'_mem hn)).2
  apply (crossing_isLUB hx hq hu).2
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨b, hb', hw'⟩ := hb w hw
  exact hw'.trans (H.le_max' b hb')

/-- The finite supremum test agrees with the stopping time when clocks avoid service ends.
See `lem:queue-crossing`. -/
theorem queueCrossing (n : ℕ) (x : Fin n → ℝ) (q s : ℝ) (a : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hs : 0 < s) (htie : avoidsEnds x q s a) :
    IsLeast {w : ℝ | 0 ≤ w ∧ exploration x q a w ≤ -s} (stopTime x q s a) ∧
      ∀ u : ℝ, 0 < u → (s ≤ crossing x q a u ↔ stopTime x q s a ≤ u) := by
  have hl := stop_isLeast (a := a) hx hq hs
  refine ⟨hl, fun u hu => ⟨?_, ?_⟩⟩
  · intro h
    by_contra hlate
    apply (strict_before hx hq htie hu.le ?_).not_ge h
    intro v hv
    exact lt_of_not_ge fun hg => hlate ((hl.2 ⟨hv.1, hg⟩).trans hv.2)
  · intro h
    have hz := hl.1.2
    have he := (crossing_isLUB (a := a) hx hq hu.le).1
      (Set.mem_image_of_mem (fun w => -exploration x q a w)
        (show stopTime x q s a ∈ Set.Icc 0 u from ⟨hl.1.1, h⟩))
    linarith

end Entrance
