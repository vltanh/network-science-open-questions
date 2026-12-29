module

public import RankTilt.Blockers

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {I V : Type} {m r D q : ℕ} {R : ℕ → Finset I}
  {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}

  {U : Finset I} {π : I ≃ V} {σ : Equiv.Perm I}

theorem localized_move (hl : localized U σ) {i : I} (hm : σ i ≠ i) :
    i ∈ U ∨ ∃ j ∈ U, σ j = i := by
  by_contra! hn
  exact hm (hl i hn.1 hn.2)

theorem changed_sites (R : ℕ → Finset I) (π : I ≃ V) (t : ℕ) (hl : localized U σ) :
    (sites R π t \ sites R (σ.symm.trans π) t).card ≤ 2*U.card := by
  have hh : sites R π t \ sites R (σ.symm.trans π) t ⊆
      (U ∪ U.map σ.toEmbedding).map π.toEmbedding := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
    rw [sites_mem] at h₁ h₂
    change σ (π.symm v) ∉ R t at h₂
    have hne : σ (π.symm v) ≠ π.symm v := fun he => h₂ (he.symm ▸ h₁)
    refine mem_map.mpr ⟨π.symm v, mem_union.mpr ?_, π.apply_symm_apply _⟩
    exact (localized_move hl hne).imp_right (fun h => mem_map.mpr h)
  refine (card_le_card hh).trans ?_
  rw [card_map, two_mul]
  simpa only [card_map] using card_union_le U (U.map σ.toEmbedding)

theorem changed_reverse (R : ℕ → Finset I) (π : I ≃ V) (t : ℕ) (hl : localized U σ) :
    (sites R (σ.symm.trans π) t \ sites R π t).card ≤ 2*U.card := by
  have h := changed_sites R π t hl
  rw [card_sdiff, inter_comm] at h
  rw [card_sdiff]
  simpa only [sites,card_map] using h

variable [Fintype I]

theorem low_changes (hr : windows m R) {t : ℕ} (ht : t ≤ m/2) (hl : localized U σ)
    (hd : ∀ i ∈ U, σ i ∈ destinations m r R charge U π) :
    (sites R π t \ sites R (σ.symm.trans π) t ⊆ U.map π.toEmbedding) ∧
    (sites R (σ.symm.trans π) t \ sites R π t ⊆ U.map (σ.trans π).toEmbedding) := by
  constructor
  · intro v hv
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
    rw [sites_mem] at h₁ h₂
    change σ (π.symm v) ∉ R t at h₂
    have hne : σ (π.symm v) ≠ π.symm v := fun he => h₂ (he.symm ▸ h₁)
    rcases localized_move hl hne with hu | ⟨j,hj,hje⟩
    · exact mem_map.mpr ⟨π.symm v, hu, π.apply_symm_apply _⟩
    · have hlow := hr.2 ht h₁
      rw [← hje] at hlow
      exact ((destination_spec (hd j hj)).1 hlow).elim
  · intro v hv
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
    rw [sites_mem] at h₁ h₂
    change σ (π.symm v) ∈ R t at h₁
    have hne : σ (π.symm v) ≠ π.symm v := fun he => h₂ (he ▸ h₁)
    rcases localized_move hl hne with hu | ⟨j,hj,hje⟩
    · exact ((destination_spec (hd _ hu)).1 (hr.2 ht h₁)).elim
    · exact mem_map.mpr ⟨j, hj, by simp [hje]⟩

omit [Fintype I] in
theorem touched_sites {S T : Finset V} (h : S \ T ⊆ U.map π.toEmbedding)
    {a : I → V} (ha : ∀ i ∈ U, π i = a i) (H : V → Finset V) :
    (∑ e ∈ S \ T, ((H e ∩ S).card:ℝ)) ≤
      (U.card:ℝ)^2 + ∑ e ∈ T, touches H U a e := by
  have hq : (S \ T).card ≤ U.card := (card_le_card h).trans_eq (card_map _)
  have hi (i : I) : ((H (a i) ∩ S).card:ℝ) ≤ U.card + ((H (a i) ∩ T).card:ℝ) := by
    have hsub : H (a i) ∩ S ⊆ (S \ T) ∪ (H (a i) ∩ T) := by
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_inter.mp he
      by_cases he' : e ∈ T
      · exact mem_union_right _ (mem_inter.mpr ⟨h₁, he'⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h₂,he'⟩)
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hq _))
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans ?_
  rw [sum_map, touches_sum]
  have hb := sum_le_sum (s := U) (fun i _ => hi i)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sq] at hb
  refine le_trans ?_ hb
  exact sum_le_sum (fun i h => by simp [ha i h])

variable [Fintype V]

omit [Fintype I] in
theorem blocked_sites {t : ℕ} (h : interactionModel D H Δ charge)
    (hc : sites R (σ.symm.trans π) t \ sites R π t ⊆ U.map (σ.trans π).toEmbedding) :
    (∑ e ∈ sites R (σ.symm.trans π) t \ sites R π t,
      charge (sites R π t) e) / (t:ℝ)^2 ≤
      ∑ i ∈ U, blocker R charge π t (π (σ i)) := by
  rw [div_eq_mul_inv, sum_mul]
  have he : (∑ e ∈ sites R (σ.symm.trans π) t \ sites R π t,
      charge (sites R π t) e * ((t:ℝ)^2)⁻¹) =
      ∑ e ∈ sites R (σ.symm.trans π) t \ sites R π t, blocker R charge π t e := by
    exact sum_congr rfl (fun e he => by simp [blocker, (mem_sdiff.mp he).2, div_eq_mul_inv])
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hc
    (fun _ _ _ => blocker_nonneg h _ _ _ _)).trans_eq ?_
  rw [sum_map]
  rfl

omit [Fintype I] in
theorem gain_range (h : interactionModel D H Δ charge) (S : Finset V) :
    0 ≤ gain (fraction Δ S) ∧ gain (fraction Δ S) ≤ 4 := by
  have hb : 0 ≤ fraction Δ S ∧ fraction Δ S ≤ 1 := by
    unfold fraction
    rcases Nat.eq_zero_or_pos S.card with he | hp
    · simp [he]
    have hp' : (1:ℝ) ≤ S.card := Nat.one_le_cast.mpr hp
    have hn : 0 < S.card * (2*(S.card:ℝ)-1) :=
      mul_pos (by linarith) (by linarith)
    exact ⟨div_nonneg (h.2.1 _).1 hn.le, (div_le_one hn).mpr (h.2.1 _).2.1⟩
  have hzero : gain 0 = 0 := by norm_num [gain]
  have hs : gainSlope 0 = 1 := by norm_num [gainSlope]
  have ht := gainTangent (fraction Δ S) 0
  have hu := gainDifference (fraction Δ S) 0
  rw [hzero, hs] at ht
  rw [hzero, sub_zero, sub_zero, abs_of_nonneg hb.1] at hu
  exact ⟨by linarith [hb.1], by linarith [hb.2, le_abs_self (gain (fraction Δ S))]⟩

omit [Fintype I] [Fintype V] in
theorem gain_change {S T : Finset V} {t : ℕ} {Z : ℝ}
    (ht : 0 < t) (hs : S.card = t) (ht' : T.card = t) (hz : 0 ≤ Z)
    (h : Δ S - Δ T ≤ Z) :
    gain (fraction Δ S) - gain (fraction Δ T) ≤ 4 * Z / (t : ℝ)^2 := by
  have hp : (1:ℝ) ≤ t := Nat.one_le_cast.mpr ht
  have hb : (t:ℝ)^2 ≤ t*(2*(t:ℝ)-1) := by nlinarith
  have hn : 0 < (t:ℝ)^2 := by positivity
  have hdiff : fraction Δ S - fraction Δ T ≤ Z / (t:ℝ)^2 := by
    rw [fraction, fraction, hs, ht', ← sub_div]
    exact (div_le_div_of_nonneg_right h (hn.le.trans hb)).trans
      (div_le_div_of_nonneg_left hz hn hb)
  have htang := gainTangent (fraction Δ T) (fraction Δ S)
  have hpos : 0 ≤ gainSlope (fraction Δ S) := by
    unfold gainSlope
    exact one_div_nonneg.mpr (by linarith [min_le_right (fraction Δ S) (3/4)])
  have h₁ := mul_le_mul_of_nonneg_left hdiff hpos
  have h₂ := mul_le_mul_of_nonneg_right (gainSlope_le (fraction Δ S)) (div_nonneg hz hn.le)
  rw [mul_div_assoc]
  linarith

omit [Fintype I] in
theorem high_change (h : interactionModel D H Δ charge)
    (hs : D ≤ m) (hr : windows m R) (π : I ≃ V)
    (hl : localized U σ) {t : ℕ} (ht : t ≤ m) (ht' : m/2 < t) :
    gain (fraction Δ (sites R π t)) - gain (fraction Δ (sites R (σ.symm.trans π) t)) ≤
      160 * (U.card:ℝ) / m := by
  let S := sites R π t
  let T := sites R (σ.symm.trans π) t
  have hc : S.card = t := sites_card hr _ ht
  have hd : T.card = t := sites_card hr _ ht
  have hp : 0 < t := by omega
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (hp.trans_le ht)
  have hq : (S \ T).card ≤ 2*U.card := changed_sites _ _ _ hl
  have hq' : (T \ S).card ≤ 2*U.card := changed_reverse _ _ _ hl
  have hi : (∑ e ∈ S \ T, ((H e ∩ S).card:ℝ)) ≤ 2*U.card*(m:ℝ) := by
    have hb := sum_le_sum (s := S \ T) (fun e _ => Nat.cast_le (α := ℝ) |>.mpr
      ((card_le_card inter_subset_left).trans ((h.1 e).trans hs) : (H e ∩ S).card ≤ m))
    rw [sum_const, nsmul_eq_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hm.le)
  have hj : (∑ e ∈ T \ S, charge S e) ≤ 2*U.card*(m:ℝ) := by
    have hb := sum_le_sum (s := T \ S) (fun e _ =>
      ((h.2.1 S).2.2.2.1 e).2.trans (Nat.cast_le.mpr hs))
    rw [sum_const, nsmul_eq_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq') hm.le)
  have hdiff : Δ S - Δ T ≤ 10 * U.card * (m:ℝ) := by
    linarith [h.2.2 _ _ (hc.trans hd.symm)]
  refine (gain_change hp hc hd (by positivity) hdiff).trans ?_
  have he : (m:ℝ) ≤ 2*t := by exact_mod_cast (show m ≤ 2*t by omega)
  have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr hp
  rw [div_le_div_iff₀ (by positivity) hm]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le he 2)
      (Nat.cast_nonneg (α := ℝ) U.card)]

theorem low_change (h : interactionModel D H Δ charge) (hr : windows m R)
    (hl : localized U σ) (hd : ∀ i ∈ U, σ i ∈ destinations m r R charge U π)
    {a : I → V} (ha : ∀ i ∈ U, π i = a i)
    {t : ℕ} (ht : 0 < t) (ht' : t ≤ m/2) :
    gain (fraction Δ (sites R π t)) - gain (fraction Δ (sites R (σ.symm.trans π) t)) ≤
      16 * (U.card:ℝ)^2 * (1/(t:ℝ)^2) +
      16 * ((∑ e ∈ sites R (σ.symm.trans π) t, touches H U a e) / (t:ℝ)^2) +
      4 * ∑ i ∈ U, blocker R charge π t (π (σ i)) := by
  let S := sites R π t
  let T := sites R (σ.symm.trans π) t
  have ht₀ : t ≤ m := by omega
  have hc : S.card = t := sites_card hr _ ht₀
  have hc' : T.card = t := sites_card hr _ ht₀
  obtain ⟨hS,hT⟩ := low_changes hr ht' hl hd
  have hp := touched_sites hS ha H
  have hb := blocked_sites h hT
  have hn : 0 ≤ ∑ e ∈ T \ S, charge S e := sum_nonneg fun e _ => ((h.2.1 S).2.2.2.1 e).1
  have hi : 0 ≤ ∑ e ∈ T, touches H U a e := sum_nonneg fun _ _ => (touches_bounds _ _ _ _).1
  have hu : Δ S - Δ T ≤ 4 * ((U.card:ℝ)^2 + ∑ e ∈ T, touches H U a e) +
      ∑ e ∈ T \ S, charge S e := by
    exact (h.2.2 S T (hc.trans hc'.symm)).trans (by gcongr)
  refine (gain_change ht hc hc' (by positivity) hu).trans ?_
  dsimp [S,T]
  rw [show ∀ x y z w : ℝ, 4 * (4*(x+y)+z) / w = 16*x*(1/w)+16*(y/w)+4*(z/w)
    by intros; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb (by norm_num)) _

end RankTilt
