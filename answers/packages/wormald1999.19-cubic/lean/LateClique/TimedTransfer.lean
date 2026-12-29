module

public import LateClique.TimedSites

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {d k n m : ℕ} {E : EdgeSet k} {S : Finset (Fin (m+k))}

open Filter Topology

def timedEvent (d m j : ℕ) (G : Graph (Fin (m+(d+1)))) (z : EdgeHistory (Fin (m+(d+1)))) : ℝ :=
  indicator (fun H => regular d H ∧ disconnected H) G * (if lateClique d m j G z then 1 else 0)

lemma timed_bounds (d j : ℕ) (hm : 0 < m) (G : Graph (Fin (m+(d+1)))) (hg : stopped d G)
    (z : EdgeHistory (Fin (m+(d+1)))) :
    (#(timedSites d m j G z):ℝ) + indicator
        (fun H => regular d H ∧ leadingShape d (d+1) H) G ≤
      timedEvent d m j G z + successNumber d (d+1) G ∧
    timedEvent d m j G z + indicator (fun H => regular d H ∧ leadingShape d (d+1) H) G ≤
      (#(timedSites d m j G z):ℝ) + indicator (fun H => regular d H ∧ disconnected H) G := by
  have ht : (#(timedSites d m j G z):ℝ) ≤ successNumber d (d+1) G :=
    Nat.cast_le.mpr (card_le_card timed_subset)
  have hs := shape_le (d+1) d (regular d) G
  unfold timedEvent
  by_cases h : lateClique d m j G z
  · have h1 : 1 ≤ (#(timedSites d m j G z):ℝ) := by
      exact_mod_cast (show 1 ≤ #(timedSites d m j G z) from card_pos.mpr (timed_exists.mpr h))
    obtain ⟨S,he,hf,_⟩ := id h
    have ha : regular d G ∧ disconnected G := ⟨hf.regular hg.1.simple he,
      hf.disconnected (by omega) (by rw [Fintype.card_fin]; omega)⟩
    rw [ite_eq_left h,mul_one]
    have heq : indicator (fun H => regular d H ∧ disconnected H) G = 1 := ite_eq_left ha
    exact ⟨by linarith,by linarith⟩
  have ht0 := not_nonempty_iff_eq_empty.mp (mt timed_exists.mp h)
  simp only [ht0,card_empty,Nat.cast_zero,ite_eq_right h,mul_zero,zero_add]
  exact ⟨shape_count d G,hs⟩

lemma timing_mass_compare (d j : ℕ) (hm : 0 < m) :
    timedMass d m j + shapeMass (m+(d+1)) d ≤
        historyMean d (timedEvent d m j) + cliqueCount (m+(d+1)) d ∧
      historyMean d (timedEvent d m j) + shapeMass (m+(d+1)) d ≤
        timedMass d m j + joint (m+(d+1)) d := by
  have ha := history_final_mono (d:=d) (fun G hg z => (timed_bounds d j hm G hg z).1)
  have hb := history_final_mono (d:=d) (fun G hg z => (timed_bounds d j hm G hg z).2)
  unfold historyMean at ha hb
  rw [history_plus,history_plus,history_graph,history_graph] at ha hb
  exact ⟨ha,hb⟩

lemma timed_range (d m j : ℕ) : 0 ≤ timedMass d m j ∧ timedMass d m j ≤ cliqueCount (m+(d+1)) d := by
  refine ⟨history_nonneg d _ _ (fun _ _ => Nat.cast_nonneg _),?_⟩
  unfold timedMass historyMean cliqueCount finalMean
  rw [← history_graph]
  exact history_mono _ _ _ (fun _ _ => Nat.cast_le.mpr (card_le_card timed_subset))

lemma timing_difference (hd : 3 ≤ d) (j : ℕ) :
    Tendsto (fun m => timing d m j - timedMass d m j / cliqueCount (m+(d+1)) d)
      (evenOrders d) (𝓝 0) := by
  obtain ⟨hp,hb,hc⟩ := clique_ratios hd
  have hl := ((hc.sub hb).sub (hb.sub_const 1).abs).comp (extend_even d)
  have hu := ((hc.const_sub 1).add (hb.sub_const 1).abs).comp (extend_even d)
  simp only [sub_self,abs_zero,add_zero] at hl hu
  have hs := (extend_even d).eventually hp
  have hx := (eventually_gt_atTop (0:ℕ)).filter_mono (evenOrders_le d)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hs,hx] with m hm hm'
    exact (ratio_sandwich hm.1 hm.2 (timed_range d m j) (timing_mass_compare d j hm')).1
  filter_upwards [hs,hx] with m hm hm'
  exact (ratio_sandwich hm.1 hm.2 (timed_range d m j) (timing_mass_compare d j hm')).2

lemma marked_rank_limit (hd : 3 ≤ d) (j : ℕ) :
    Tendsto (fun m => timedMass d m j / cliqueCount (m+(d+1)) d)
      (evenOrders d) (𝓝 (rankCDF (fullSet (d+1)) j)) := by
  have h := (rankTest_limit (Nat.succ_pos d) hd (full_target d) j).const_sub 1
  rw [missed,sub_sub_cancel] at h
  apply h.congr'
  filter_upwards [marked_eventually_pos (Nat.succ_pos d) hd (full_target d)] with m hm
  have he (σ : Schedule (d+1)) : rankHit j σ = 1 - rankTest j σ := by
    unfold rankHit rankTest
    split <;> simp
  have hp : 0 < ((m+(d+1)).choose (d+1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  simp only [timed_mass,site_count,he,mul_div_mul_left _ _ hp.ne',marked_compl,sub_div,div_self hm.ne']

end LateClique
