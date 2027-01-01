module

public import CliqueSubdivisions.Sampling

/-! The second moment of the rescaled number of edges. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n k : ℕ}

theorem width_pos (hn : 0 < n) (D : ℕ) : 0 < width n D :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem rescaled_strict (hn : 0 < n) (D : ℕ) : StrictMono (rescaled n D) := by
  intro u v huv
  exact div_lt_div_of_pos_right (by linarith) (width_pos hn D)

theorem edgeProb_mem (n D : ℕ) (u : ℝ) : edgeProb n D u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem edge_nonneg (n D : ℕ) (u : ℝ) (S : EdgeSet n) :
    0 ≤ independent (edgeProb n D u) S :=
  independent_nonneg (edgeProb_mem n D u).1 (edgeProb_mem n D u).2 _

private theorem edge_card (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = n * ((n:ℝ)-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,ih,Nat.cast_succ]
    ring

private theorem small_exponents (D : ℕ) (hD : 4 ≤ D) :
    0 < 1 / (D:ℝ) ∧ 1 / (D:ℝ) < 1 / 2 := by
  have h : (4:ℝ) ≤ D := by exact_mod_cast hD
  constructor
  · positivity
  · rw [div_lt_iff₀ (by linarith : (0:ℝ) < D)]
    linarith

private theorem width_grows (D : ℕ) (hD : 4 ≤ D) :
    Tendsto (fun n => width n D) atTop atTop :=
  (tendsto_rpow_atTop (show 0 < 1 - 1 / (D:ℝ) by
    linarith [(small_exponents D hD).2])).comp tendsto_natCast_atTop_atTop

private theorem width_ratio (D : ℕ) (hD : 4 ≤ D) :
    Tendsto (fun n : ℕ => width n D / n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (small_exponents D hD).1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  change (n:ℝ) ^ (-(1 / (D:ℝ))) = _
  rw [width,Real.rpow_sub hn',Real.rpow_one,Real.rpow_neg hn'.le]
  field_simp

private theorem width_sq_ratio (D : ℕ) (hD : 4 ≤ D) :
    Tendsto (fun n : ℕ => (n:ℝ) / (width n D)^2) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < 1 - 2 * (1 / (D:ℝ)) by
    linarith [(small_exponents D hD).2])).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  change (n:ℝ) ^ (-(1 - 2 * (1 / (D:ℝ)))) = _
  rw [show -(1 - 2 * (1 / (D:ℝ))) = 1 - (1 - 1/(D:ℝ))*((2:ℕ):ℝ) by push_cast; ring,
    Real.rpow_sub hn', Real.rpow_one, Real.rpow_mul_natCast hn'.le]
  rfl

theorem edge_scale (D : ℕ) (hD : 4 ≤ D) (u : ℝ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ) * edgeProb n D u - 1) * (n:ℝ) ^ (1 / (D:ℝ)) = u := by
  have hl : Tendsto (fun n : ℕ => ((n:ℝ) + u * width n D) / (n:ℝ)^2)
      atTop (𝓝 0) := by
    apply (((width_ratio D hD).const_mul u).const_add 1 |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr
    intro n
    by_cases h : n = 0
    · simp [h]
    have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    field_simp
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hp hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := width_pos hn D
  rw [edgeProb,min_eq_right hp.le,max_eq_right (by positivity),width,
    Real.rpow_sub hn',Real.rpow_one]
  have : 0 < (n:ℝ) ^ (1 / (D:ℝ)) := by positivity
  field_simp
  ring

theorem independent_concentration (D : ℕ) (hD : 4 ≤ D) (p : ℕ → ℝ) (x : ℝ)
    (ht : Tendsto (fun n : ℕ => ((n:ℝ)*p n-1)*(n:ℝ)^(1/(D:ℝ))) atTop (𝓝 x)) :
    Tendsto (fun n => ∑ S : EdgeSet n, independent (p n) S *
      (rescaled n D S.card - x)^2) atTop (𝓝 0) := by
  let μ (n : ℕ) := (n.choose 2:ℝ) * p n
  have hm : Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop (𝓝 1) := by
    have h := (ht.mul (width_ratio D hD)).add_const 1
    rw [mul_zero,zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have : 0 < (n:ℝ) ^ (1 / (D:ℝ)) := by positivity
    rw [width,Real.rpow_sub hn',Real.rpow_one]
    field_simp
    ring
  have hp : Tendsto p atTop (𝓝 0) := by
    apply (hm.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  have hc : Tendsto (fun n => rescaled n D (μ n)) atTop (𝓝 x) := by
    have h := ht.sub (hm.div_atTop (width_grows D hD))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have : 0 < (n:ℝ) ^ (1 / (D:ℝ)) := by positivity
    unfold rescaled μ
    rw [edge_card,width,Real.rpow_sub hn',Real.rpow_one]
    field_simp
    ring
  have hv := (((width_sq_ratio D hD).add (hc.div_atTop
    (width_grows D hD))).const_mul 2).mul (hp.const_sub 1)
  have h := hv.add ((hc.sub_const x).pow 2)
  norm_num at h
  apply h.congr
  intro n
  have he (S : EdgeSet n) : rescaled n D S.card - x =
      (2 / width n D) * S.card + (-(n:ℝ) / width n D - x) := by
    unfold rescaled
    ring
  simp_rw [he]
  rw [independent_sq]
  unfold rescaled μ
  ring

theorem clock_concentration (D : ℕ) (hD : 4 ≤ D) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n => ∑ S : EdgeSet n, independent (edgeProb n D u) S *
      (rescaled n D S.card - u)^2) atTop (𝓝 0) := by
  apply independent_concentration D hD
  exact tendsto_const_nhds.congr' ((edge_scale D hD u hu).mono fun _ h => h.symm)

end

end CliqueSubdivisions
