module

public import LateClique.Duration

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

variable {d : ℕ} {M : ℕ → ℕ}

lemma conflict_limit (d : ℕ) (hm : Tendsto M atTop atTop) :
    Tendsto (fun m => conflictCost d (M m ^ 3) (M m)) atTop (𝓝 0) := by
  have hx := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  have hy : Tendsto (fun m => (M m:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hx
  have h1 := (hx.const_div_atTop (3*d)).const_add 1
  have h3 := (hy.const_div_atTop (3*d)).const_add 1
  have ht := ((((h1.div h3 (by norm_num)).pow 2).mul
    ((hy.const_div_atTop 1).const_add 2)).mul_const (d:ℝ)).mul (hx.const_div_atTop 1)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [hx.eventually_gt_atTop 0] with m hm
  simp only [Function.comp_apply,conflictCost,shifted,Nat.cast_pow,Pi.div_apply] at *
  field_simp

lemma Window.ready_law (h : Window M) (h3 : Window (fun m => M m^3))
    (hd : 2 ≤ d) :
    Tendsto (fun m => run d (indicator (fun G => ¬ ready d G)) (d*m/2-M m)
      (emptyGraph : Graph (Fin m))) atTop (𝓝 0) := by
  have ht := (h3.few_misses hd).add (conflict_limit d h.large)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun m => (prob_bounds _ _ _ _).1) ?_
  have hd' : 1 ≤ d := by omega
  filter_upwards [h.fit hd',h3.fit hd', h.large.eventually (eventually_ge_atTop 1)]
    with m hs hs' hm
  have hp := population_bound (Fin m) hd' hs.1 (le_self_pow₀ hm (by decide : 3 ≠ 0))
    (by rw [Fintype.card_fin]; exact hs'.2)
  rw [Fintype.card_fin] at hp
  exact hp

lemma clock_compare (d m i : ℕ) (ε : ℝ) :
    1 ≤ clockSuccess d m i ε +
      (run d (indicator (fun G => ¬ ready d G)) (d*m/2-i) (emptyGraph : Graph (Fin m)) +
       (measured d m i (-ε) early + measured d m i ε overdue)) := by
  let ok (G : Graph (Fin m)) (x : ℝ) := if ready d G ∧ |x| ≤ ε then (1:ℝ) else 0
  let bad := indicator (fun G : Graph (Fin m) => ¬ ready d G)
  have h (G : Graph (Fin m)) (x : ℝ) :
      1 ≤ ok G x + (bad G + (early G (x + -ε) + overdue G (x+ε))) := by
    unfold ok bad indicator early overdue
    by_cases h : ready d G
    · simp only [h,true_and,not_true,ite_false,zero_add,abs_le]
      split <;> split <;> split <;> norm_num
      rename_i hn _ _
      exact False.elim (hn ⟨by linarith,by linarith⟩)
    simp only [h,false_and,ite_false,not_false_eq_true,ite_true]
    split <;> split <;> linarith
  have hc := track_mono d (d*m/2-i) emptyGraph (center d m i) h
  rw [track_const,track_plus,track_plus,track_run,track_plus,track_shift,track_shift] at hc
  exact hc

lemma clock_upper (d m i : ℕ) (ε : ℝ) : clockSuccess d m i ε ≤ 1 := by
  unfold clockSuccess
  refine le_trans (track_mono _ _ _ _ (g := fun _ _ => 1) ?_) (track_const _ _ _ _ _).le
  intro G x
  split <;> simp

/-- Joint concentration of exposure and the configuration of the active vertices. See `prop:population`. -/
theorem clockLaw (d : ℕ) (hd : 2 ≤ d) (M : ℕ → ℕ)
    (hm : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hs : Filter.Tendsto (fun m : ℕ => (M m:ℝ)^3 / Real.log m)
      Filter.atTop (nhds 0)) (ε : ℝ) (he : 0 < ε) :
    Filter.Tendsto (fun m => clockSuccess d m (M m) ε)
      Filter.atTop (nhds 1) := by
  obtain ⟨h,h3⟩ := windows_cube hm hs
  have ht := (h.ready_law h3 hd).add
    ((h.rapid (d := d) (by omega) (neg_neg_of_pos he)).add (h.slow hd he))
  have hb := ht.const_sub 1
  rw [add_zero,add_zero,sub_zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds
    (.of_forall fun m => sub_le_iff_le_add.mpr (clock_compare d m (M m) ε))
    (.of_forall fun m => clock_upper _ _ _ _)

end LateClique
