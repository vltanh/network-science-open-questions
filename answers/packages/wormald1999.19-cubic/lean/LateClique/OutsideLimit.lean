module

public import LateClique.OutsideLabel

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {s k n K d t : ℕ} {G : Graph (Fin n)}
  {S T : Finset (Fin n)} {P : EdgeSet k} {F : EdgeSet K}
  {m r : Fin s → ℕ} {E : ∀ i, EdgeSet (m i)} {e : Pieces m r ≃ Fin K}

open Filter Topology

lemma isolated_indicator (d : ℕ) (P : EdgeSet k) (G : Graph (Fin n)) :
    (k.factorial:ℝ) * isolatedLabel d P G =
      ∑ f : Fin k ↪ Fin n, indicator (fun J => regular d J ∧ occurrence P f J) G := by
  by_cases hr : regular d G
  · rw [isolatedLabel,ite_eq_left hr,mul_div_cancel₀ _ (by positivity),Fintype.card_subtype]
    simp [indicator,hr,sum_boole]
  simp [isolatedLabel,indicator,hr]

lemma isolated_mean (hf : Target d P) (n : ℕ) :
    finalMean d (V:=Fin n) (isolatedLabel d P) =
      (n.descFactorial k:ℝ) * process (V:=Fin k ⊕ Fin (n-k)) d (realizes d P) /
      k.factorial := by
  let g (f : Fin k ↪ Fin n) := indicator (fun J => regular d J ∧ occurrence P f J)
  rw [eq_div_iff (by positivity : (k.factorial:ℝ) ≠ 0),mul_comm,← final_scale]
  simp_rw [isolated_indicator]
  rw [final_sum _ g]
  have hh (f : Fin k ↪ Fin n) (_ : f ∈ univ) :
      finalMean d (g f) = process (V:=Fin k ⊕ Fin (n-k)) d (realizes d P) :=
    occurrence_mean hf _
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin]

lemma labelled_limit (hd : 3 ≤ d) (hk : 1 ≤ k) (hf : Target d P) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb P P j) atTop (𝓝 L) ∧
      Tendsto (fun n => finalMean (V:=Fin n) d (isolatedLabel d P) * (log n)^(k*(d-1)))
        (evenOrders d) (𝓝 ((2*((d-1).factorial:ℝ))^k * L / k.factorial)) := by
  obtain ⟨L,hL,ht,hr⟩ := prescribedLaw hk hd P hf
  refine ⟨L,hL,ht,?_⟩
  have heven := target_even_exterior hf (by omega)
  have h := ((((factorial_quotient k).mono_left (evenOrders_le d)).mul
    (hr.comp (exterior_tendsto (evenOrders_le d) heven))).div_const (k.factorial:ℝ))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [(eventually_ge_atTop k).filter_mono (evenOrders_le d)] with n hn
  have hn' : 0 < n := hk.trans hn
  simp only [Function.comp_apply,Nat.sub_add_cancel hn,costScale,isolated_mean hf]
  rw [mul_pow,Nat.mul_comm k,pow_mul]
  field_simp

lemma label_residue_limit (hd : 3 ≤ d) (hk : 1 ≤ k) (hf : Target d P) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun j : ℕ => (j:ℝ)^k * tailProb P P j) atTop (𝓝 L) ∧
      Tendsto (fun n => finalMean (V:=Fin n) d (outsideLabel d P) * (log n)^(k*(d-1)))
        (evenOrders d) (𝓝 ((2*((d-1).factorial:ℝ))^k * L / k.factorial)) := by
  obtain ⟨L,hL,ht,h⟩ := labelled_limit hd hk hf
  obtain ⟨η,hη,hr⟩ := cut_remainder_limit hd k
  have hl := evenOrders_le d
  have hm := h.sub ((hr.mono_left hl).const_mul (2^k+1))
  rw [mul_zero,sub_zero] at hm
  refine ⟨L,hL,ht,tendsto_of_tendsto_of_tendsto_of_le_of_le' hm h ?_ ?_⟩
  · filter_upwards [(eventually_ge_atTop (4*k)).filter_mono hl,
      (eventual_linear (2*k) hη).filter_mono hl] with n hn hη'
    have h₁ := final_mono (d:=d) (V:=Fin n)
      (fun J hs => (missing_label hs.1.simple hf hn hη').2)
    rw [final_plus,final_scale] at h₁
    have hp := pow_nonneg (Real.log_natCast_nonneg n) (k*(d-1))
    linarith only [mul_le_mul_of_nonneg_right h₁ hp]
  filter_upwards [(eventually_ge_atTop (4*k)).filter_mono hl,
    (eventual_linear (2*k) hη).filter_mono hl] with n hn hη'
  exact mul_le_mul_of_nonneg_right (final_mono
    (fun J hs => (missing_label hs.1.simple hf hn hη').1))
    (pow_nonneg (Real.log_natCast_nonneg _) _)

lemma regular_normalize (hd : 3 ≤ d)
    (f : ℕ → ℝ) (t : ℕ) {L : ℝ}
    (h : Tendsto (fun n => f n * (log n)^t) (evenOrders d) (𝓝 L)) :
    Tendsto (fun n => f n / finish n d * (log n)^t) (evenOrders d) (𝓝 L) := by
  have hh := h.div (finishLaw d (by omega)) one_ne_zero
  rw [div_one] at hh
  exact hh.congr' (.of_forall fun n => (div_mul_eq_mul_div (f n) (finish n d) _).symm)

lemma tail_residue_limit (hd : 3 ≤ d) (k : ℕ) {L : ℝ}
    (h : Tendsto (fun n =>
      process (V:=Fin n) d (fun J => regular d J ∧ outsideSize J = k) * (log n)^(k*(d-1)))
        (evenOrders d) (𝓝 L)) :
    Tendsto (fun n =>
      process (V:=Fin n) d (fun J => regular d J ∧ k ≤ outsideSize J) * (log n)^(k*(d-1)))
        (evenOrders d) (𝓝 L) := by
  obtain ⟨η,hη,hr⟩ := cut_remainder_limit hd k
  have hl := evenOrders_le d
  have hm := h.add (hr.mono_left hl)
  rw [add_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hm ?_ ?_
  · filter_upwards [(eventually_ge_atTop (4*k)).filter_mono hl] with n hn
    exact mul_le_mul_of_nonneg_right (final_mono
      (fun J hs => (missing_tail hs.1.simple hn d η).1))
      (pow_nonneg (Real.log_natCast_nonneg _) _)
  filter_upwards [(eventually_ge_atTop (4*k)).filter_mono hl] with n hn
  have h₁ := final_mono (d:=d) (V:=Fin n)
    (fun J hs => (missing_tail hs.1.simple hn d η).2)
  rw [final_plus] at h₁
  have hp := pow_nonneg (Real.log_natCast_nonneg n) (k*(d-1))
  unfold process
  unfold finalMean at h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₁ hp]

lemma outside_all (hk : 1 ≤ k) (A : EdgeSet k → ℝ)
    (h : ∀ F ∈ shapes d k,
      Tendsto (fun n => finalMean (V:=Fin n) d (outsideLabel d F) * (log n)^(k*(d-1)))
        (evenOrders d) (𝓝 (A F))) :
    Tendsto (fun n => process (V:=Fin n) d (fun G => regular d G ∧ outsideSize G = k) *
      (log n)^(k*(d-1))) (evenOrders d) (𝓝 (∑ F ∈ shapes d k, A F)) := by
  have ht := tendsto_finsetSum (f:=fun F n => finalMean (V:=Fin n) d (outsideLabel d F)
    * (log n)^(k*(d-1))) (a:=A) (shapes d k) h
  refine ht.congr' ?_
  filter_upwards [(eventually_ge_atTop (4*k)).filter_mono (evenOrders_le d)] with n hn
  rw [← sum_mul,← final_sum d (outsideLabel d)]
  congr 1
  exact le_antisymm (final_mono (d:=d) (V:=Fin n)
    fun G hs => (outsideLabel_sum hs.1.simple hk hn d).le)
    (final_mono fun G hs => (outsideLabel_sum hs.1.simple hk hn d).ge)

end LateClique
