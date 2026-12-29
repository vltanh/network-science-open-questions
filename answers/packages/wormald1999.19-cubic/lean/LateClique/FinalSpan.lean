module

public import LateClique.TimingLaw
public import LateClique.HistoryShape

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {d m : ℕ}

open Filter Topology

def spanEvent (d m r : ℕ) (G : Graph (Fin (m+(d+1)))) (w : EdgeHistory (Fin (m+(d+1)))) : ℝ :=
  indicator (fun H => regular d H ∧ disconnected H) G *
    (if r < finalSpan d m G w then 1 else 0)

lemma span_split (j : ℕ) (G : Graph (Fin (m+(d+1)))) (w : EdgeHistory (Fin (m+(d+1)))) :
    spanEvent d m ((d+1).choose 2 + j) G w + timedEvent d m j G w =
      indicator (fun H => regular d H ∧ disconnected H) G *
        (if ∃ i, lateClique d m i G w then 1 else 0) := by
  unfold spanEvent timedEvent finalSpan
  by_cases h : ∃ i, lateClique d m i G w
  · have he : lateClique d m j G w ↔ Nat.find h ≤ j := by
      refine ⟨Nat.find_min' h,fun hj => ?_⟩
      obtain ⟨S, hs, hc, hr⟩ := Nat.find_spec h
      exact ⟨S, hs, hc, hr.trans hj⟩
    simp only [dite_eq_left h, ite_eq_left h, Nat.add_lt_add_iff_left, he]
    split_ifs <;> first | omega | simp
  have hn : ¬lateClique d m j G w := fun hj => h ⟨j,hj⟩
  simp [h,hn]

lemma span_bounds (d m j : ℕ) :
    rareRegularShape (m+(d+1)) d - timing d m j ≤ spanTail d m ((d+1).choose 2 + j) ∧
    spanTail d m ((d+1).choose 2 + j) ≤ 1 - timing d m j := by
  let t := fun G w => spanEvent d m ((d+1).choose 2 + j) G w + timedEvent d m j G w
  have ha : process (V := Fin (m+(d+1))) d
      (fun G => regular d G ∧ leadingShape d (d+1) G) ≤ historyMean d t := by
    unfold process historyMean
    rw [← history_graph]
    apply history_mono
    intro G w
    rw [show t G w = _ from span_split j G w]
    by_cases h : regular d G ∧ leadingShape d (d+1) G
    · obtain ⟨hreg,hdc,S,hs,hf,_⟩ := h
      have hx : ∃ i, lateClique d m i G w := ⟨_,S,hs,hf,le_rfl⟩
      rw [ite_eq_left hx,mul_one]
      exact shape_le _ _ _ _
    have hz : indicator (fun H => regular d H ∧ leadingShape d (d+1) H) G = 0 := ite_eq_right h
    rw [hz]
    exact mul_nonneg (indicator_nonneg _ _) (by split <;> simp)
  have hb : historyMean d t ≤ joint (m+(d+1)) d := by
    unfold historyMean joint process
    rw [← history_graph]
    apply history_mono
    intro G w
    rw [show t G w = _ from span_split j G w]
    split
    · simp
    simpa using indicator_nonneg (fun H => regular d H ∧ disconnected H) G
  have hn : 0 ≤ joint (m+(d+1)) d := (prob_bounds _ _ _ _).1
  have ht : spanTail d m ((d+1).choose 2 + j) + timing d m j =
      historyMean d t / joint (m+(d+1)) d := by
    unfold t historyMean
    rw [history_plus,add_div]
    rfl
  rw [sub_le_iff_le_add,le_sub_iff_add_le,ht]
  refine ⟨div_le_div_of_nonneg_right ha hn,?_⟩
  by_cases h : joint (m+(d+1)) d = 0
  · simp [h]
  exact (div_le_iff₀ (lt_of_le_of_ne hn (Ne.symm h))).mpr (by simpa)

lemma span_limit (hd : 3 ≤ d) (j : ℕ) :
    Tendsto (fun m => spanTail d m ((d+1).choose 2 + j)) (evenOrders d)
      (𝓝 (1 - rankCDF (fullSet (d+1)) j)) := by
  obtain ⟨_,_,_,_,hs,_⟩ := disconnectionLaw d hd
  have hc := cliqueTiming d hd j
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((hs.comp (extend_even d)).sub hc) (hc.const_sub 1)
    (fun m => (span_bounds d m j).1) (fun m => (span_bounds d m j).2)

lemma span_truncated (d m r : ℕ) :
    (∑ j ∈ range r, spanTail d m ((d+1).choose 2 + j)) ≤ spanMean d m := by
  unfold spanTail spanMean
  rw [← divide_sum]
  apply div_le_div_of_nonneg_right _ (prob_bounds _ _ _ _).1
  let f := fun j => spanEvent d m ((d+1).choose 2 + j)
  change (∑ j ∈ range r, historyMean d (f j)) ≤ _
  unfold historyMean
  rw [← history_sum _ _ _ (range r) f]
  apply history_mono
  intro H w
  simp only [f,spanEvent,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (indicator_nonneg _ _)
  have hsub : (range r).filter (fun i => (d+1).choose 2 + i < finalSpan d m H w) ⊆
      range (finalSpan d m H w) := by
    intro i hi
    exact mem_range.mpr (lt_of_le_of_lt (Nat.le_add_left _ _) (mem_filter.mp hi).2)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card hsub).trans_eq (card_range _)

lemma span_mean_limit (hd : 3 ≤ d) : Tendsto (spanMean d) (evenOrders d) atTop := by
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨_,_,_,_,hv⟩ := rankTail (Nat.succ_pos d) hd _ (full_target d)
  obtain ⟨r,hr⟩ := (hv.eventually_gt_atTop a).exists
  have ht := tendsto_finsetSum (f:=fun j m => spanTail d m ((d+1).choose 2 + j))
    (a:=fun j => 1 - rankCDF (fullSet (d+1)) j) (range r) (fun j _ => span_limit hd j)
  filter_upwards [ht.eventually_const_lt hr] with m hm
  exact hm.le.trans (span_truncated d m r)

/-- Given a disconnected regular finish, the final segment length has divergent mean
and, in the cubic case, eventual median nine. See `cor:span`. -/
theorem finalSpanLaw :
    (∀ d : ℕ, 3 ≤ d → Filter.Tendsto (spanMean d) (evenOrders d) Filter.atTop) ∧
    (∀ᶠ m in evenOrders 3, 1/2 < spanTail 3 m 8 ∧ spanTail 3 m 9 < 1/2) := by
  refine ⟨fun d hd => span_mean_limit hd,?_⟩
  obtain ⟨_,_,_,_,_,_,h₂,h₃,_⟩ := cubicMedian
  have hl : 1/2 < 1 - rankCDF (fullSet 4) 2 := by linarith
  have hu : 1 - rankCDF (fullSet 4) 3 < 1/2 := by linarith
  exact ((span_limit (d:=3) le_rfl 2).eventually_const_lt hl).and
    ((span_limit (d:=3) le_rfl 3).eventually_lt_const hu)

end LateClique
