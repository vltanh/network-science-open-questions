module

public import DirectedKernels.Bound

public section

namespace DirectedKernels

variable {V E : Type*} [Fintype V] [Fintype E] {K : Heart V E}
  {w : E → ℕ} {r n s : ℕ}

theorem parameters (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) : total w = order K w + r := by
  have ht : total w = ∑ e, (w e - 1 + 1) := by
    exact Finset.sum_congr rfl fun e _ => (Nat.sub_add_cancel (hw e)).symm
  rw [Finset.sum_add_distrib] at ht
  simp at ht
  unfold order
  omega

theorem heart_size [DecidableEq V] (hsize : Fintype.card E = Fintype.card V + r)
    (h : Reduced K) : Fintype.card V ≤ 2 * r ∧ Fintype.card E ≤ 3 * r := by
  have hd := Finset.sum_le_sum (s := Finset.univ) (fun v _ => h v)
  rw [Finset.sum_add_distrib, Finset.sum_card_fiberwise_eq_card_filter,
    Finset.sum_card_fiberwise_eq_card_filter] at hd
  simp at hd
  omega

theorem cap_size [DecidableEq V] (hsize : Fintype.card E = Fintype.card V + r)
    (h : Reduced K) (s : ℕ) (w : E → ℕ) : total (cap s w) ≤ 3 * r * (s + 1) := by
  have hs := Finset.univ.sum_le_card_nsmul (cap s w) (s + 1) (fun e _ => min_le_right _ _)
  simp at hs
  exact hs.trans (Nat.mul_le_mul_right _ (heart_size hsize h).2)

omit [Fintype V] [Fintype E] in
theorem cap_legal (hs : 1 ≤ s) (hw : Legal K w) : Legal K (cap s w) := by
  have he : ∀ e, cap s w e = 1 → w e = 1 := by
    intro e h
    unfold cap at h
    omega
  exact ⟨fun e => lt_min (hw.1 e) (by omega), fun e h => hw.2.1 e (he e h),
    fun e f h g => hw.2.2 e f (he e h) (he f g)⟩

lemma threshold_iff (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) (hm : order K w = n + s) :
    Allows K w 0 n ↔ Threshold K w r s := by
  have ht := parameters (K := K) hsize hw
  unfold Threshold Allows
  have hs : ∀ t, t + 0 ≤ n ↔ t + (r + s) ≤ total w := by intro t; omega
  simp only [hs]

variable [DecidableEq E]

theorem classification (hs : 1 ≤ s)
    (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) (hm : order K w = n + s) :
    Allows K w 0 n ↔ Tests K (cap s w) (r + s) (total (cap s w)) := by
  exact (threshold_iff hsize hw hm).trans ((truncation hs hsize hw).trans
    (metric (fun e => lt_min (hw e) (by omega))))

theorem exact_classification (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) (hm : order K w = n + s) :
    Allows K w 0 n ∧ ¬ Allows K w 0 (n - 1) ↔
      Tests K (cap s w) (r + s) (total (cap s w)) ∧
      ¬ Tests K (cap (s + 1) w) (r + (s + 1)) (total (cap (s + 1) w)) := by
  have hm' : order K w = n - 1 + (s + 1) := by omega
  exact and_congr (classification hs hsize hw hm)
    (not_congr (classification (by omega) hsize hw hm'))

theorem exact_ceiling (hn : 1 ≤ n)
    (hsize : Fintype.card E = Fintype.card V + r) (h : Strong K)
    (hw : ∀ e, 0 < w e) (hm : order K w = n) :
    Allows K w 0 n ∧ ¬ Allows K w 0 (n - 1) ↔
      ¬ Tests K (cap 1 w) (r + 1) (total (cap 1 w)) := by
  have hm' : order K w = n - 1 + 1 := by omega
  have hc := (threshold_iff (s := 0) hsize hw hm).mpr (ceiling hsize h hw)
  rw [and_iff_right hc]
  exact not_congr (classification le_rfl hsize hw hm')

end DirectedKernels
