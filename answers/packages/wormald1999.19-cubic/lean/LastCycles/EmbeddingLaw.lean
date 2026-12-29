module

public import LastCycles.RunPrefix
public import LateClique.RemainderLimit
public import LastCycles.PositiveFlow

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

open Filter Topology

lemma embedding_error (hd : 2 ≤ d) (hS : 0 ≤ S) (he : oriented E) (hk : Fintype.card A ≤ #E) :
    Tendsto (fun n : ℕ => prefixAvg d n S (placed E) -
      (n.descFactorial (Fintype.card A):ℝ) / (n:ℝ)^(#E) * profile d E (fun _ => 0) S)
      atTop (𝓝 0) := by
  let u := profile d E (fun _ => 0) S
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h₀ := patternLimit d hd (profile d) (profile_flow (by omega)) E he
    (fun _ => 0) S hS (ε/2) (by positivity)
  filter_upwards [h₀,eventually_ge_atTop 1] with n hn hn'
  let g (f : A ↪ Fin n) := prefixAvg d n S (indicator (contains d E (fun _ => 0) f))
  let Z := (n:ℝ)^(#E)
  have hz : 0 < Z := by unfold Z; positivity
  have hh : (n.descFactorial (Fintype.card A):ℝ) ≤ Z := by
    unfold Z
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_right hn' hk)
  have ht (a : A ↪ Fin n) (_ : a ∈ univ) : |Z * g a - u| ≤ ε/2 := hn a
  have hb := (abs_sum_le_sum_abs _ _).trans (sum_le_sum ht)
  rw [sum_sub_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_univ,Fintype.card_embedding_eq,Fintype.card_fin] at hb
  rw [Real.dist_eq,sub_zero,prefix_count]
  change |(∑ a, g a) - _ / Z * u| < _
  apply lt_of_mul_lt_mul_left _ hz.le
  rw [← abs_of_pos hz,← abs_mul,abs_of_pos hz,mul_sub,← mul_assoc Z,
    mul_div_cancel₀ _ hz.ne']
  exact hb.trans_lt ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_lt
    (mul_lt_mul_of_pos_left (by linarith) hz))

lemma embedding_limit (hd : 2 ≤ d) (hS : 0 ≤ S) (he : oriented E)
    (hk : Fintype.card A = #E) :
    Tendsto (fun n : ℕ => prefixAvg d n S (placed E)) atTop
      (𝓝 (profile d E (fun _ => 0) S)) := by
  have hh := factorial_quotient (Fintype.card A)
  have ht := embedding_error hd hS he hk.le
  rw [← hk] at ht
  simpa using ht.add (hh.mul_const (profile d E (fun _ => 0) S))

lemma embedding_vanishes (hd : 2 ≤ d) (hS : 0 ≤ S) (he : oriented E)
    (hk : Fintype.card A < #E) :
    Tendsto (fun n : ℕ => prefixAvg d n S (placed E)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (n.descFactorial (Fintype.card A):ℝ) / (n:ℝ)^(#E))
      atTop (𝓝 0) := by
    have hc := (tendsto_pow_atTop (show #E-Fintype.card A ≠ 0 by omega)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply ((factorial_quotient (Fintype.card A)).div_atTop hc).congr'
    exact .of_forall fun n => by
      simp only [Function.comp_apply,div_div,← pow_add,Nat.add_sub_of_le hk.le]
  simpa using (embedding_error hd hS he hk.le).add
    (hh.mul_const (profile d E (fun _ => 0) S))

end LastCycles
