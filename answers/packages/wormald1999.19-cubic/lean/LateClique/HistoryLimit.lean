module

public import LateClique.HistoryTransfer

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {m k d t j : ℕ} {E U : EdgeSet k} {R : Finset (Fin m)}
  {G : Graph (Fin k ⊕ Fin m)} {I : Graph (Fin k)} {J : Graph (Fin m)}
  {x y : Fin k} {v w : Fin m} {g : Schedule k → EdgeHistory (Fin m) → ℝ}

open Filter Topology

lemma marked_compl (d : ℕ) (E : EdgeSet k) (g : Schedule k → EdgeHistory (Fin m) → ℝ) :
    markedMean d E (fun σ w => 1 - g σ w) =
      process (V:=Fin k ⊕ Fin m) d (realizes d E) - markedMean d E g := by
  simp only [markedMean,historyMean,mul_sub,mul_one,history_sub,history_graph,process]

lemma independent_compl (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E)
    (hg : ∀ σ w, 0 ≤ g σ w ∧ g σ w ≤ 1) :
    independentMean d E (fun σ w => 1 - g σ w) = 1 - independentMean d E g := by
  have h (w : EdgeHistory (Fin m)) :
      lawMean E (fun σ => 1 - g σ w) = 1 - lawMean E (fun σ => g σ w) :=
    lawMean_compl hk hd he (f:=fun σ => g σ w) (fun σ => hg σ w)
  unfold independentMean historyMean
  unfold lawMean at h
  simp only [h,history_sub,history_const]

lemma history_limit (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E)
    (f : ∀ m, Schedule k → EdgeHistory (Fin m) → ℝ)
    (hf : ∀ m σ z, 0 ≤ f m σ z ∧ f m σ z ≤ 1) :
    Tendsto (fun m => markedMean d E (f m) /
      process (V:=Fin k ⊕ Fin m) d (realizes d E) - independentMean d E (f m))
      (evenOrders d) (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨history_lower hk hd he f hf,?_⟩
  intro B hB
  have hc := history_lower hk hd he (fun m σ z => 1 - f m σ z)
    (fun m σ z => ⟨sub_nonneg.mpr (hf m σ z).2,sub_le_self _ (hf m σ z).1⟩) (-B)
    (by linarith)
  filter_upwards [hc,marked_eventually_pos hk hd he] with m h hp
  rw [marked_compl,independent_compl hk hd he (hf m),sub_div,div_self hp.ne'] at h
  linarith

/-- Conditional on a regular finish with the prescribed isolated graph E, the full
exterior edge history and internal schedule approach the independent model in total variation. See `main:history`. -/
theorem historyLaw {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d) (E : EdgeSet k) (he : Target d E) :
    (∀ᶠ m in evenOrders d, 0 < process (V := Fin k ⊕ Fin m) d (realizes d E)) ∧
    ∀ g : ∀ m, Schedule k → EdgeHistory (Fin m) → ℝ,
      (∀ m σ w, 0 ≤ g m σ w ∧ g m σ w ≤ 1) →
      Filter.Tendsto (fun m : ℕ => markedMean d E (g m) /
        process (V := Fin k ⊕ Fin m) d (realizes d E) - independentMean d E (g m))
        (evenOrders d) (nhds 0) := by
  exact ⟨marked_eventually_pos hk hd he,history_limit hk hd he⟩

def rankTest (j : ℕ) (σ : Schedule k) : ℝ := if firstRank σ ≤ j then 0 else 1

lemma rankTest_limit (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) (j : ℕ) :
    Tendsto (fun m => markedMean (m:=m) d E (fun σ _ => rankTest j σ) /
      process (V:=Fin k ⊕ Fin m) d (realizes d E)) (evenOrders d) (𝓝 (missed E j)) := by
  have hsum : HasSum (fun σ => scheduleProb E σ * rankTest j σ) (missed E j) := by
    apply ((scheduleLaw hk hd E he).2.2.1.sub ((scheduleLaw hk hd E he).2.2.2.2.2 j)).congr_fun
    intro σ
    unfold rankTest
    split <;> simp
  have htest (m : ℕ) : independentMean (m:=m) d E (fun σ _ => rankTest j σ) = missed E j := by
    rw [independentMean,historyMean,history_const,hsum.tsum_eq]
  have ht := (historyLaw hk hd E he).2 (fun _ σ _ => rankTest j σ)
    (by intros; unfold rankTest; split <;> simp)
  simpa only [htest,sub_add_cancel,zero_add] using ht.add_const (missed E j)

lemma rankTest_sum (σ : Schedule k) (r : ℕ) :
    (∑ j ∈ range r, rankTest j σ) ≤ (firstRank σ:ℝ) := by
  have heq : (∑ j ∈ range r, rankTest j σ) =
      ∑ j ∈ (range r).filter (fun i => i < firstRank σ), (1:ℝ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    unfold rankTest
    split_ifs <;> first | rfl | omega
  rw [heq,sum_const,nsmul_eq_mul,mul_one]
  have hsub : (range r).filter (fun i => i < firstRank σ) ⊆ range (firstRank σ) :=
    fun i hi => mem_range.mpr (mem_filter.mp hi).2
  exact_mod_cast (card_le_card hsub).trans_eq (card_range _)

lemma rankTest_bound (E : EdgeSet k) (m d r : ℕ) :
    (∑ j ∈ range r, markedMean (m:=m) d E (fun σ _ => rankTest j σ) /
      process (V:=Fin k ⊕ Fin m) d (realizes d E)) ≤
      markedMean (m:=m) d E (fun σ _ => firstRank σ) /
        process (V:=Fin k ⊕ Fin m) d (realizes d E) := by
  rw [← divide_sum]
  apply div_le_div_of_nonneg_right _ (prob_bounds _ _ _ _).1
  let f (j : ℕ) (H : Graph (Fin k ⊕ Fin m)) (w : EdgeHistory (Fin k ⊕ Fin m)) :=
    indicator (realizes d E) H * rankTest j (readHistory w).1
  unfold markedMean historyMean
  rw [← history_sum _ _ _ (range r) f]
  apply history_mono
  intro H w
  simp only [f,← mul_sum]
  apply mul_le_mul_of_nonneg_left (rankTest_sum _ r)
  unfold indicator
  split <;> simp

lemma mean_rank_limit (hk : 1 ≤ k) (hd : 3 ≤ d) (he : Target d E) :
    Tendsto (fun m => markedMean (m:=m) d E (fun σ _ => firstRank σ) /
      process (V:=Fin k ⊕ Fin m) d (realizes d E)) (evenOrders d) atTop := by
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨_,_,_,_,hdv⟩ := rankTail hk hd E he
  obtain ⟨r,hr⟩ := (hdv.eventually_gt_atTop a).exists
  have ht := tendsto_finsetSum (f:=fun j m =>
    markedMean (m:=m) d E (fun σ _ => rankTest j σ) /
      process (V:=Fin k ⊕ Fin m) d (realizes d E)) (a:=missed E)
      (range r) (fun j _ => rankTest_limit hk hd he j)
  filter_upwards [ht.eventually_const_lt hr] with m hm
  exact hm.le.trans (rankTest_bound E m d r)

end LateClique
