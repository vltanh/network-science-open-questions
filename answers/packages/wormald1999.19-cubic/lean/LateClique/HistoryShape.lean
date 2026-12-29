module

public import LateClique.HistoryCount
public import LateClique.Disconnection

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Sum

variable {d k n m : ℕ} {E : EdgeSet k} {S : Finset (Fin (m+k))}

open Filter Topology

lemma clique_ratios (hd : 3 ≤ d) :
    (∀ᶠ n in evenOrders d, 0 < joint n d ∧ 0 < cliqueCount n d) ∧
    Tendsto (fun n => cliqueCount n d / joint n d) (evenOrders d) (𝓝 1) ∧
    Tendsto (fun n => shapeMass n d / joint n d) (evenOrders d) (𝓝 1) := by
  obtain ⟨L,hL,ht,hp⟩ := prescribedLaw (Nat.succ_pos d) hd _ (full_target d)
  have h0 : 0 < regularConstant d L := by unfold regularConstant; positivity
  let D := (d+1)*(d-1)
  have hc : Tendsto (fun n : ℕ => (log n)^D * cliqueCount n d)
      (evenOrders d) (𝓝 (regularConstant d L)) := by
    rw [regularConstant]
    push_cast
    exact isolated_count_limit (evenOrders_le d) (exterior_even_regular d)
      (by simpa only [realizes_clique] using hp)
  obtain ⟨L',ht',_,hj,hs,_⟩ := disconnectionLaw d hd
  have heq := tendsto_nhds_unique ht ht'
  subst L'
  have hh := finishLaw d (by omega)
  have he : Tendsto (fun n : ℕ => joint n d * (log n)^D)
      (evenOrders d) (𝓝 (regularConstant d L)) := by
    have h := hj.mul hh
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hh.eventually_const_lt zero_lt_one] with n hn
    have hi : D = d^2-1 := by unfold D; rw [Nat.mul_comm,log_index (by omega)]
    rw [hi,conditional,mul_right_comm,div_mul_cancel₀ _ hn.ne']
  refine ⟨?_,?_,hs⟩
  · filter_upwards [he.eventually_const_lt h0,hc.eventually_const_lt h0] with n hn hn'
    have h := pow_nonneg (Real.log_natCast_nonneg n) D
    exact ⟨pos_of_mul_pos_left hn h,pos_of_mul_pos_right hn' h⟩
  have h := hc.div he h0.ne'
  rw [div_self h0.ne'] at h
  apply h.congr'
  filter_upwards [(log_nat_large.eventually_gt_atTop 0).filter_mono (evenOrders_le d)] with n hn
  rw [Pi.div_apply,mul_comm _ (cliqueCount n d)]
  exact mul_div_mul_right _ _ (pow_ne_zero D hn.ne')

lemma ratio_sandwich {a b c u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : 0 ≤ v ∧ v ≤ b) (h : v + c ≤ u + b ∧ u + c ≤ v + a) :
    c / a - b / a - |b / a - 1| ≤ u / a - v / b ∧
      u / a - v / b ≤ 1 - c / a + |b / a - 1| := by
  have hi : u / a - v / b = (u-v) / a + (b / a - 1) * (v / b) := by
    field_simp
    ring
  have h0 : 0 ≤ v / b := div_nonneg hv.1 hb.le
  have h1 : v / b ≤ 1 := (div_le_one hb).mpr hv.2
  have hab : |(b / a - 1) * (v / b)| ≤ |b / a - 1| := by
    rw [abs_mul,abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hl : (c-b) / a ≤ (u-v) / a := div_le_div_of_nonneg_right (by linarith [h.1]) ha.le
  have hu : (u-v) / a ≤ (a-c) / a := div_le_div_of_nonneg_right (by linarith [h.2]) ha.le
  rw [sub_div] at hl
  rw [sub_div a,div_self ha.ne'] at hu
  rw [hi]
  exact ⟨by linarith [(abs_le.mp hab).1], by linarith [(abs_le.mp hab).2]⟩

lemma extend_even (d : ℕ) :
    Tendsto (fun m => m+(d+1)) (evenOrders d) (evenOrders d) := by
  apply tendsto_inf.mpr
  constructor
  · exact tendsto_atTop_mono (fun m => Nat.le_add_right m (d+1))
      (tendsto_id.mono_left (evenOrders_le d))
  apply tendsto_principal.mpr
  filter_upwards [evenOrders_even d] with m hm
  rw [Nat.mul_add]
  exact hm.add (Nat.even_mul_succ_self _)

lemma disconnected_mass_pos (hd : 3 ≤ d) :
    ∀ᶠ m in evenOrders d, 0 < joint (m+(d+1)) d :=
  (extend_even d).eventually ((clique_ratios hd).1.mono (fun _ h => h.1))

lemma shape_test_limit (hd : 3 ≤ d)
    (f : ∀ m, EdgeHistory (Fin (m+(d+1))) → ℝ)
    (hf : ∀ m w, 0 ≤ f m w ∧ f m w ≤ 1) :
    Tendsto (fun m =>
      disconnectedHistory (m+(d+1)) d (f m) -
      markedCount d (d+1) (f m) / cliqueCount (m+(d+1)) d) (evenOrders d) (𝓝 0) := by
  obtain ⟨hp,hb,hc⟩ := clique_ratios hd
  have hl := ((hc.sub hb).sub (hb.sub_const 1).abs).comp (extend_even d)
  have hu := ((hc.const_sub 1).add (hb.sub_const 1).abs).comp (extend_even d)
  simp only [sub_self,abs_zero,add_zero] at hl hu
  have hs := (extend_even d).eventually hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hs] with m hm
    exact (ratio_sandwich hm.1 hm.2 (markedCount_bounds d (d+1) (hf m))
      (count_compare d (hf m))).1
  filter_upwards [hs] with m hm
  exact (ratio_sandwich hm.1 hm.2 (markedCount_bounds d (d+1) (hf m))
    (count_compare d (hf m))).2

lemma disconnected_history_limit (hd : 3 ≤ d)
    (f : ∀ m, EdgeHistory (Fin (m+(d+1))) → ℝ)
    (hf : ∀ m w, 0 ≤ f m w ∧ f m w ≤ 1) :
    Tendsto (fun m =>
      disconnectedHistory (m+(d+1)) d (f m) -
        independentMean d (fullSet (d+1)) (uniformSites (d+1) m (f m)))
      (evenOrders d) (𝓝 0) := by
  have h := (historyLaw (Nat.succ_pos d) hd _ (full_target d)).2
    (fun m => uniformSites (d+1) m (f m)) (fun m => uniform_range _ _ (hf m))
  have ha := (shape_test_limit hd f hf).add h
  rw [add_zero] at ha
  apply ha.congr'
  filter_upwards with m
  rw [count_ratio]
  ring

end LateClique
