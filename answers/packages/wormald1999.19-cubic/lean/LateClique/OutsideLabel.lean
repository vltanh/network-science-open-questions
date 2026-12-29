module

public import LateClique.Records

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {s k n K d t : ℕ} {G : Graph (Fin n)}
  {S T : Finset (Fin n)} {P : EdgeSet k} {F : EdgeSet K}
  {m r : Fin s → ℕ} {E : ∀ i, EdgeSet (m i)} {e : Pieces m r ≃ Fin K}

def isolatedLabel (d : ℕ) (F : EdgeSet k) (G : Graph (Fin n)) :=
  if regular d G then (Fintype.card (Occurrences F G):ℝ) / k.factorial else 0

lemma isolated_sum (hs : Simple G) (d k : ℕ) :
    ∑ F ∈ shapes d k, isolatedLabel d F G =
      indicator (regular d) G * cutNumber k G := by
  by_cases hr : regular d G
  · simp only [isolatedLabel,ite_eq_left hr,indicator,one_mul,div_eq_mul_inv,← sum_mul]
    rw [← Nat.cast_sum,records_count hs hr,Nat.cast_mul,cutNumber,mul_assoc,
      mul_inv_cancel₀ (by positivity),mul_one]
  simp [isolatedLabel,indicator,hr]

lemma isolated_nonneg (d : ℕ) (F : EdgeSet k) (G : Graph (Fin n)) :
    0 ≤ isolatedLabel d F G := by unfold isolatedLabel; split <;> positivity

lemma isolated_le (hs : Simple G) (hf : Target d P) :
    isolatedLabel d P G ≤ cutNumber k G := by
  have hh : P ∈ shapes d k := mem_filter.mpr ⟨mem_univ _,hf⟩
  refine le_trans (single_le_sum (fun F _ => isolated_nonneg d F G) hh) ?_
  rw [isolated_sum hs]
  unfold indicator
  split
  · rw [one_mul]
  rw [zero_mul]
  exact cutNumber_nonneg _ _

lemma outsideLabel_sum (hs : Simple G) (hk : 1 ≤ k) (hn : 4*k ≤ n) (d : ℕ) :
    ∑ F ∈ shapes d k, outsideLabel d F G =
      indicator (fun J => regular d J ∧ outsideSize J = k) G := by
  by_cases he : outsideSize G = k
  · obtain ⟨S,hS,hh⟩ := outside_unique hs hk hn he
    have hc : cutNumber k G = 1 := by
      have ho : cutSets k G = {S} := by
        ext T
        exact ⟨fun h => mem_singleton.mpr (hh T h),by rw [mem_singleton]; rintro rfl; exact hS⟩
      simp [cutNumber,ho]
    have hi := isolated_sum hs d k
    simp only [hc,mul_one,isolatedLabel,indicator] at hi
    simpa only [outsideLabel,indicator,he,and_true] using hi
  simp [outsideLabel,indicator,he]

lemma outside_normalization (hk : 1 ≤ k) (hn : 4*k ≤ n) (d : ℕ) :
    ∑ F ∈ shapes d k, outsideShape n d F = outsideMass n d k := by
  have he (J : Graph (Fin n)) (hj : stopped d J) := outsideLabel_sum hj.1.simple hk hn d
  have he' : finalMean d (V:=Fin n) (fun G => ∑ F ∈ shapes d k, outsideLabel d F G) =
      process (V:=Fin n) d (fun G => regular d G ∧ outsideSize G = k) :=
    le_antisymm (final_mono fun G h => (he G h).le) (final_mono fun G h => (he G h).ge)
  rw [final_sum d (outsideLabel d)] at he'
  simp only [finalMean,Fintype.card_fin] at he'
  rw [outsideMass,← he']
  simp only [outsideShape,div_eq_mul_inv,sum_mul]

variable {η : ℝ}

lemma missing_label (hs : Simple G) (hf : Target d P) (hn : 4*k ≤ n)
    (hη : 2*(k:ℝ) ≤ η*n) :
    outsideLabel d P G ≤ isolatedLabel d P G ∧
    isolatedLabel d P G ≤ outsideLabel d P G + (2^k+1)*remainder k η G := by
  have hp := cutRemainder_nonneg k η G
  have hq : 0 ≤ (2^k+1)*remainder k η G := by positivity
  by_cases he : outsideSize G = k
  · simp only [isolatedLabel,outsideLabel,he,and_true]
    exact ⟨le_rfl,le_add_of_nonneg_right hq⟩
  have ho : outsideLabel d P G = 0 := by simp [outsideLabel,he]
  rw [ho,zero_add]
  refine ⟨isolated_nonneg _ _ _,(isolated_le hs hf).trans ?_⟩
  by_cases hc : (cutSets k G).Nonempty
  · obtain ⟨S,hS⟩ := hc
    have hi := middleCuts_injection hS hn hη
    obtain ⟨hk,h⟩ := cutSets_mem.mp hS
    have hh := outside_at_least h (by omega)
    have ht := tail_remainder hs hn (by omega : k < outsideSize G) η
    rw [add_mul,one_mul]
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (middleCuts_card k η G) (by positivity : 0 ≤ (2:ℝ)^k)) ht)
    unfold cutNumber
    exact_mod_cast hi
  rw [cutNumber,not_nonempty_iff_eq_empty.mp hc,card_empty,Nat.cast_zero]
  exact hq

lemma missing_tail (hs : Simple G) (hn : 4*k ≤ n) (d : ℕ) (η : ℝ) :
    indicator (fun J => regular d J ∧ outsideSize J = k) G ≤
      indicator (fun J => regular d J ∧ k ≤ outsideSize J) G ∧
    indicator (fun J => regular d J ∧ k ≤ outsideSize J) G ≤
      indicator (fun J => regular d J ∧ outsideSize J = k) G + remainder k η G := by
  have hp := cutRemainder_nonneg k η G
  by_cases hr : regular d G
  · rcases lt_trichotomy (outsideSize G) k with h|h|h
    · simp [indicator,hr,h.ne,h.not_ge,hp]
    · simp [indicator,hr,h,hp]
    simp [indicator,hr,h.ne',h.le,tail_remainder hs hn h η]
  simp [indicator,hr,hp]

end LateClique
