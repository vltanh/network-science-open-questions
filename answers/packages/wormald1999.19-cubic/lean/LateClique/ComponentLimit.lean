module

public import LateClique.ComponentBounds

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

variable {d k m : ℕ} {a : ℕ → ℝ} {L : ℝ}

lemma perturb_lower (k : ℕ) {x : ℝ} (hx : x < L) :
    ∃ ε : ℝ, 0 < ε ∧ x < exp (-(k:ℝ)*ε) * L := by
  have ht := ((tendsto_id (α:=ℝ) (x:=𝓝[>] 0)).mono_right nhdsWithin_le_nhds)
  have hh := ((ht.const_mul (-(k:ℝ))).rexp.mul_const L)
  simp only [mul_zero,Real.exp_zero,one_mul,id_eq] at hh
  exact ((eventually_mem_nhdsWithin (a:=0) (s:=Set.Ioi (0:ℝ))).and
    (hh.eventually_const_lt hx)).exists

lemma perturb_upper (k : ℕ) (C : ℝ) {x : ℝ} (hx : L < x) :
    ∃ ε : ℝ, 0 < ε ∧ exp (k*ε) * L + C * (ε*5) < x := by
  have ht := ((tendsto_id (α:=ℝ) (x:=𝓝[>] 0)).mono_right nhdsWithin_le_nhds)
  have hh := ((ht.const_mul (k:ℝ)).rexp.mul_const L).add ((ht.mul_const 5).const_mul C)
  simp only [mul_zero,Real.exp_zero,one_mul,id_eq,zero_mul,add_zero] at hh
  exact ((eventually_mem_nhdsWithin (a:=0) (s:=Set.Ioi (0:ℝ))).and
    (hh.eventually_lt_const hx)).exists

lemma weighted_limit (d k : ℕ) (ha : Tendsto (fun j : ℕ => ((2*j:ℕ):ℝ)^k * a j)
    atTop (𝓝 L)) :
    Tendsto (fun m => scaledTarget d k (cutoffIndex m) (a (cutoffIndex m))) atTop
      (𝓝 (((d-1).factorial:ℝ)^k * L)) :=
  (ha.comp cutoff_large).const_mul _

lemma success_limit (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => clockSuccess d m (cutoffIndex m) ε) atTop (𝓝 1) :=
  clockLaw d (by omega) _ cutoff_large cutoff_small ε hε

lemma failure_limit (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => failureCost d m (cutoffIndex m) ε ε) atTop (𝓝 (ε*5)) := by
  simpa only [failureCost,sub_self,mul_zero,add_zero] using
    (((success_limit hd hε).const_sub 1).const_mul ε⁻¹).const_add (ε*5)

lemma scaled_squeeze (hd : 3 ≤ d) (hk : 1 ≤ k)
    (E : ∀ m, Graph (Fin k ⊕ Fin m) → Prop) (he : ∀ m, onSides (E m))
    (hc : ∀ i m, endCost d i (E m) (a i)) (hn : ∀ i, 0 ≤ a i)
    (ha : Tendsto (fun j : ℕ => ((2*j:ℕ):ℝ)^k * a j) atTop (𝓝 L)) :
    Tendsto (fun m => costScale d m ^ k * process d (E m)) (evenOrders d)
      (𝓝 (((d-1).factorial:ℝ)^k * L)) := by
  have w := base_wide hd hk
  have hf := cutoff_window.fit w.one
  have ht := weighted_limit d k ha
  have hb := stage_limit d k
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨ε,hε,hx⟩ := perturb_lower k hx
    have h1 := (((hb.neg.rexp.mul_const (exp (-(k:ℝ)*ε))).mul ht).mul
        (success_limit hd hε))
    simp only [neg_zero,Real.exp_zero,one_mul,mul_one] at h1
    rw [evenOrders,eventually_inf_principal]
    filter_upwards [h1.eventually_const_lt hx,hf,eventually_gt_atTop (1:ℕ)] with m hm hfit hm1
    intro hem
    exact lt_of_lt_of_le hm (scaled_lower hd (he m) hem hm1 hfit.1 hfit.2 (hc _ _) ε)
  intro x hx
  let C := (isolationPrice d*baseMass d*k)^k
  obtain ⟨ε,hε,hx⟩ := perturb_upper k C hx
  have hg := scaledGain_limit hd hk
  have h2 := (hb.rexp.mul ((ht.const_mul (exp (k*ε))).add (hg.mul (failure_limit hd hε)))).add
      ((remainder_limit d k w.pos).mul hg)
  simp only [Real.exp_zero,one_mul,zero_mul,add_zero] at h2
  rw [evenOrders,eventually_inf_principal]
  filter_upwards [h2.eventually_lt_const hx,hf,eventually_gt_atTop (1:ℕ),
    ample_eventually d k,cutoff_large.eventually (eventually_ge_atTop (baseIndex d k))]
    with m hm hfit hm1 hamp hM
  intro hem
  exact lt_of_le_of_lt (scaled_upper hd hk (he m) hem hm1 hamp hM hfit.2
    (hc _ _) (hn _) ε hε) hm

lemma translated_ratio (k : ℕ) :
    Tendsto (fun m : ℕ => ((m+k:ℕ):ℝ) / m) atTop (𝓝 1) := by
  have ht := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (k:ℝ)).const_add 1
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [Nat.cast_add,add_div,div_self (by positivity)]

lemma translated_log (k : ℕ) :
    Tendsto (fun m : ℕ => log (m+k:ℕ) / log m) atTop (𝓝 1) := by
  have ht := (((translated_ratio k).log one_ne_zero).mul
    (tendsto_inv_atTop_zero.comp log_nat_large)).const_add 1
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),log_nat_large.eventually_gt_atTop 0]
    with m hm hl
  simp only [Function.comp_apply]
  rw [Real.log_div (by positivity) (by positivity)]
  field_simp
  ring

lemma translate_cost (d k : ℕ) :
    Tendsto (fun m : ℕ => costScale d (m+k) / costScale d m) atTop (𝓝 1) := by
  have ht := (translated_ratio k).mul ((translated_log k).pow (d-1))
  rw [one_pow,mul_one] at ht
  apply ht.congr'
  filter_upwards with m
  rw [costScale,costScale,div_pow,div_mul_div_comm]

lemma component_estimate (hd : 3 ≤ d) (hk : 1 ≤ k)
    (E : ∀ m, Graph (Fin k ⊕ Fin m) → Prop) (he : ∀ m, onSides (E m))
    (hc : ∀ i m, endCost d i (E m) (a i)) (hn : ∀ i, 0 ≤ a i)
    (ha : Tendsto (fun j : ℕ => ((2*j:ℕ):ℝ)^k * a j) atTop (𝓝 L)) :
    Tendsto (fun m => costScale d (m+k) ^ k * process d (E m)) (evenOrders d)
      (𝓝 (((d-1).factorial:ℝ)^k * L)) := by
  have ht := (((translate_cost d k).pow k).mono_left (evenOrders_le d)).mul
    (scaled_squeeze hd hk E he hc hn ha)
  rw [one_pow,one_mul] at ht
  apply ht.congr'
  filter_upwards [(eventually_gt_atTop (1:ℕ)).filter_mono (evenOrders_le d)] with m hm
  rw [← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero k (costScale_pos d hm).ne')]

end LateClique
