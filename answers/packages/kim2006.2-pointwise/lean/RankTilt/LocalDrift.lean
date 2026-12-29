module

public import RankTilt.PairKernel

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [Fintype V] {m D t : ℕ} {H : V → Finset V}
variable {a b w δ : ℝ} {e i f j : V} {U : Finset V}
variable {g : (Fin m ≃ V) → ℝ}

theorem tie_sum (h : pairModel D H) (i : V) : (∑ j, tie H i j) = D := by
  simpa [h.1 i] using (tie_expand H i (fun _ => 1)).symm

theorem average_sign (h : pairModel D H) (hm : 0 < m) (hc : Fintype.card V = m)
    (S : Finset V) (hs : S.card ≤ 3) (e f : V) :
    |auxiliaries m S (fun i j => crossSign H e i f j) - tie H e f| ≤ (D+14:ℝ)/m := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have ht (v : V) : (∑ i, tie H i v) = D := by
    rw [sum_congr rfl (fun i _ => tie_symm h i v),tie_sum h]
  have he : (∑ i, ∑ j, crossSign H e i f j) / (m:ℝ)^2 =
      tie H e f - (D:ℝ)/m := by
    simp only [crossSign,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      card_univ,hc,tie_sum h,← mul_sum,ht]
    field_simp
    ring
  have hu := auxiliary_error hm S (fun i j => crossSign H e i f j) 2 2
    (fun _ => 2) (fun _ => by norm_num)
    (fun i => (sum_abs_bound _ (fun j _ => cross_bound H e i f j)).trans_eq
      (by rw [card_univ,hc])) (fun i j => cross_bound H e i f j)
    (by simp [hc])
  rw [he,abs_sub_comm] at hu
  have hs' : (S.card:ℝ) ≤ 3 := by exact_mod_cast hs
  have hw := hu.trans (div_le_div_of_nonneg_right (show (S.card:ℝ)*2 +
    (S.card+1:ℝ)*2 ≤ 14 by linarith) hp.le)
  have hn : (0:ℝ) ≤ D/(m:ℝ) := by positivity
  rw [abs_le] at hw ⊢
  constructor
  · linear_combination hw.1
  · linear_combination hw.2 + 2*hn

theorem auxiliaries_linear (m : ℕ) (S : Finset V) (B X : V → V → ℝ) (c : ℝ) :
    auxiliaries m S (fun i j => B i j + c * X i j) =
      auxiliaries m S B + c * auxiliaries m S X := by
  simp only [auxiliaries,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

variable [Nonempty (Fin m ≃ V)]

private theorem spectator_collision (hg : Spectator H a b U t w δ g)
    (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Ioc 0 m) (he : e ∉ U) (hf : f ∉ U) :
    let F := pairExponent m H a
    let S := insert e (insert f U)
    let B := fun i j => mean F b (fun π => g π * signedTest e i f j t π)
    |mean F b (fun π => g π * (centredSite π t e * centredSite π t f)) -
      auxiliaries m S B| ≤ 350 * momentScale m D t a w := by
  let F := pairExponent m H a
  let S := insert e (insert f U)
  let p := (t:ℝ)/m
  have hw := (abs_nonneg _).trans hg.coeff
  have hp : 0 ≤ p := by unfold p; positivity
  have hm : 0 < m := by have := hr.1; omega
  have hs : (S.card:ℝ) ≤ 3 := by
    exact_mod_cast (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ hg.card)))
  have hc (v) (hv : v ∉ U) :
      mean F b (fun π => |g π| * (present π t v + p)) ≤ 49*p*w := by
    have he' := exterior_live h hr hb (hg.card.trans (by decide)) (mem_Ioc.mp ht).2
      hg.support.abs (fun _ => abs_nonneg _) hv
    simp only [mul_add,mean_add,mean_mul]
    unfold F p
    linear_combination he' + (7*((t:ℝ)/m)) * hg.envelope.first
  apply (average_collision F g b hm (mem_Ioc.mp ht).2 e f S _ (hc e he) (hc f hf)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (scale_harmonic (mem_Ioc.mp ht).1 D hr.2.2.1 hw) (by norm_num : (0:ℝ) ≤ 350))
  change _ ≤ 350 * (p*w/m * harmonicTail m 0)
  have hh := le_mul_of_one_le_right (show 0 ≤ p*w/m by positivity) (harmonic_one hm)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 350))
  rw [← mul_div_assoc 350]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right (show 2*(S.card:ℝ)+1 ≤ 7 by linarith)
    (by positivity : 0 ≤ 49*p*w)).trans (by nlinarith [mul_nonneg hp hw])

private theorem spectator_sign (hg : Spectator H a b U t w δ g)
    (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Ioc 0 m)
    (e f : V) (S : Finset V) (hs : S.card ≤ 3) :
    |b*a*δ*kernel m t * (auxiliaries m S (fun i j => crossSign H e i f j) - tie H e f)| ≤
      15 * momentScale m D t a w := by
  have hm : 0 < m := by have := hr.1; omega
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hw := (abs_nonneg _).trans hg.coeff
  have ha := hr.2.2.1
  have ht' := (mem_Ioc.mp ht).2
  have hk := kernel_upper hm ht'
  have hc : Fintype.card V = m := regime_card
  have hl := harmonic_nonneg m 0
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg ha,abs_of_nonneg hk.1]
  apply (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_of_le_one_left ha hb.2)
    hg.coeff (abs_nonneg _) ha) hk.2 hk.1 (by positivity))
    (average_sign h hm hc S hs e f) (abs_nonneg _) (by positivity)).trans
  have hu : a * (D + 14:ℝ) ≤ 15 := by linarith [(regime_small hr).1,(regime_small hr).2]
  have hy : (t:ℝ)/m ≤ 1 := probability_le ht' hm
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (scale_harmonic (mem_Ioc.mp ht).1 D ha hw) (by norm_num : (0:ℝ) ≤ 15))
  have hz := (mul_le_mul_of_nonneg_right hu (show 0 ≤ (t:ℝ)/m by positivity)).trans
    (show 15*((t:ℝ)/m) ≤ 15 by linarith)
  linear_combination ((t:ℝ)/m * w/m * harmonicTail m 0) * hz


theorem Spectator.drift (hg : Spectator H a b U t w δ g)
    (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Ioc 0 m)
    (he : e ∉ U) (hf : f ∉ U) (hef : e ≠ f) :
    |mean (pairExponent m H a) b (fun π => g π * (centredSite π t e * centredSite π t f)) +
      b*a*tie H e f*δ*kernel m t| ≤ ((t:ℝ)/m)^2 * w * pairError m D t a := by
  let F := pairExponent m H a
  let S := insert e (insert f U)
  let B := fun i j => mean F b (fun π => g π * signedTest e i f j t π)
  let X := fun i j => crossSign H e i f j
  let c := b*a*δ*kernel m t
  let R := momentScale m D t a w
  let M := mean F b (fun π => g π * (centredSite π t e * centredSite π t f))
  have hm : 0 < m := by have := hr.1; omega
  have hw := (abs_nonneg _).trans hg.coeff
  have hs : S.card ≤ 3 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ hg.card)))
  have hp : 0 ≤ R := (mul_nonneg (show 0 ≤ ((t:ℝ)/m)*w/m by positivity)
    (harmonic_nonneg m 0)).trans (scale_harmonic (mem_Ioc.mp ht).1 D hr.2.2.1 hw)
  have hx : |M - auxiliaries m S B| ≤ 350 * R := spectator_collision hg h hr hb ht he hf
  have hy : |c * (auxiliaries m S X - tie H e f)| ≤ 15 * R :=
    spectator_sign hg h hr hb ht e f S hs
  have hz : |auxiliaries m S B + c * auxiliaries m S X| ≤ 1000000000000 * R := by
    rw [← auxiliaries_linear]
    refine auxiliaries_bound regime_card hm S _ _ (by positivity) (fun i hi j hj => ?_)
    rw [show c * X i j = b*a*crossSign H e i f j*δ*kernel m t by unfold c X; ring]
    exact hg.signed_mean h hr hb ht (free_of_aux he hf hef hi hj)
  have hscale : ((t:ℝ)/m)^2 * w * pairError m D t a = 10000000000000 * R := by
    unfold R momentScale pairError costScale
    ring
  rw [hscale]
  change |M + _| ≤ _
  rw [show M + b*a*tie H e f*δ*kernel m t =
      M - auxiliaries m S B + (auxiliaries m S B + c * auxiliaries m S X) -
        c * (auxiliaries m S X - tie H e f) by unfold c; ring]
  exact (abs_sub _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add hx hz)) hy).trans (by linarith))

/-- The leading correlation under the pair tilt has a negative sign on adjacent labels. -/
theorem pairDrift {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (t : ℕ) (ht : t ∈ Ioc 0 m) (e f : V) (hne : e ≠ f) :
    |mean (pairExponent m H a) b (fun π => centredSite π t e * centredSite π t f) +
      b*a*tie H e f*kernel m t| ≤ ((t:ℝ)/m)^2 * pairError m D t a := by
  have hh := (constant_spectator (m:=m) h hr hb (mem_Ioc.mp ht).2).drift
    h hr hb ht (show e ∉ ∅ by simp) (show f ∉ ∅ by simp) hne
  simpa only [one_mul,mul_one] using hh

/-- For distinct labels the centred cubic has no first-order kernel term. -/
theorem tripleDrift {V : Type} [Fintype V] {m D : ℕ} [Nonempty (Fin m ≃ V)]
    {H : V → Finset V} {a b : ℝ} (h : pairModel D H) (hr : pairRegime m D a)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (t : ℕ) (ht : t ∈ Ioc 0 m)
    (e f g : V) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    |mean (pairExponent m H a) b
      (fun π => centredSite π t e * centredSite π t f * centredSite π t g)| ≤
        ((t:ℝ)/m)^3 * pairError m D t a := by
  have hh := (centred_spectator (m:=m) h hr hb (mem_Ioc.mp ht).2 g).drift h hr hb ht
    (show e ∉ ({g} : Finset V) by simp [heg]) (show f ∉ ({g} : Finset V) by simp [hfg]) hef
  simp only [mul_zero,zero_mul,add_zero] at hh
  rw [pow_succ]
  simpa only [mul_comm (centredSite _ _ g)] using hh


end RankTilt
