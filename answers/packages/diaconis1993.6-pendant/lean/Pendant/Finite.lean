module

public import Pendant.High
public import Pendant.Concentration

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

lemma extensionConstant_pos (r : ℕ) (hr : 2 ≤ r) : 0 < extensionConstant r := by
  have hp : (0:ℝ) ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast show 1 ≤ r by omega)
  unfold extensionConstant
  positivity

lemma finiteLoss_pos (r : ℕ) (n m s e : ℝ) (hr : 2 ≤ r)
    (hm : 0 < m) (hs : 0 < s) (he : s < e) : 0 < finiteLoss r n m s e := by
  have hp : (0:ℝ) < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast show 1 < r by omega)
  have hc := extensionConstant_pos r hr
  have he' := hs.trans he
  unfold finiteLoss
  positivity

omit [DecidableEq V] in
lemma scale_le_one (r : ℕ) (hr : 0 < r) (hn : r < Fintype.card V) :
    projectionScale V r ≤ 1 := by
  have h : (r:ℝ) < Fintype.card V := by exact_mod_cast hn
  have h' : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact (div_le_one (sub_pos.mpr (h'.trans_lt h))).mpr (sub_le_sub_left h' _)

private lemma combine_cut (r n m s e k S T Y Z D : ℝ)
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hs : 0 < s) (he : s < e)
    (hk : 0 < k) (hk' : k ≤ 1) (hS : 0 ≤ S) (hY : 0 ≤ Y) (hD : 0 ≤ D)
    (hproj : S + Y/k*(m*(e-s)/(n*s+m*(e-s))) ≤ T)
    (hscalar : Z ≤ (r-1)*S + (m/n)^2*Y + m/n*D) :
    S ≤ T ∧ Z ≤ max (r-1) ((n*s+m*(e-s))/(m*(e-s))) * T + D := by
  let θ := m*(e-s) / (n*s+m*(e-s))
  let L := max (r-1) ((n*s+m*(e-s))/(m*(e-s)))
  have hp : 0 < m*(e-s) := mul_pos hm (sub_pos.mpr he)
  have hsum := add_pos (mul_pos hn hs) hp
  have hθ : 0 < θ := div_pos hp hsum
  have hle : m/n ≤ 1 := (div_le_one hn).mpr hmn
  have hsq : (m/n)^2 ≤ 1 := by
    nlinarith only [hle,div_pos hm hn]
  have hL : 0 < L := lt_of_lt_of_le (div_pos hsum hp) (le_max_right ..)
  have hmul : 1 ≤ L*θ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (r-1) _) hθ.le)
    unfold θ
    field_simp
    exact le_rfl
  have hcut : S + (m/n)^2*Y*θ ≤ T := by
    apply le_trans _ hproj
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ hθ.le
    apply le_trans (mul_le_of_le_one_left hY hsq)
    exact (le_div_iff₀ hk).mpr (mul_le_of_le_one_right hY hk')
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans hcut,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right
    (show r-1 ≤ L from le_max_left ..) hS
  have h₂ := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (m/n)^2*Y)
  change Z ≤ L*T+D
  linarith only [hscalar,mul_le_mul_of_nonneg_left hcut hL.le,h₁,h₂,
    mul_le_mul_of_nonneg_right hle hD]

private lemma combine_mass (r : ℕ) (n m s e γ S W Y Z D E k : ℝ)
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hs : 0 < s) (he : s < e) (hγ : 0 < γ)
    (hk : 0 < k) (hk' : k ≤ 1) (hS : 0 ≤ S) (hY : 0 ≤ Y) (hD : 0 ≤ D)
    (hproj : s*γ*(S + Y/k*(m*(e-s)/(n*s+m*(e-s)))) ≤ E)
    (hscalar : Z ≤ ((r:ℝ)-1)*S + (m/n)^2*Y + m/n*D)
    (hconc : e*γ*D ≤ extensionConstant r * E)
    (hmass : W ≤ n*(Z + 5*r*e/m*S + (2+4*e/m)*E/(e*γ))) :
    W ≤ n*finiteLoss r n m s e * (E/(s*γ)) := by
  let T := E/(s*γ)
  have hT : S + Y/k*(m*(e-s)/(n*s+m*(e-s))) ≤ T := by
    apply (le_div_iff₀ (mul_pos hs hγ)).mpr
    rw [mul_comm]
    exact hproj
  obtain ⟨h₁,h₂⟩ := combine_cut r n m s e k S T Y Z D hn hm hmn hs he hk hk' hS hY hD hT hscalar
  have he' := hs.trans he
  have hd : D ≤ extensionConstant r*s/e*T := by
    apply le_of_mul_le_mul_left _ (mul_pos he' hγ)
    apply le_trans hconc
    unfold T
    field_simp
    exact le_rfl
  have h₃ : (2+4*e/m)*E/(e*γ) = (2+4*e/m)*s/e*T := by
    unfold T
    field_simp
  rw [h₃] at hmass
  apply hmass.trans
  rw [mul_assoc n (finiteLoss ..),finiteLoss]
  apply mul_le_mul_of_nonneg_left _ hn.le
  change _ ≤ (max ((r:ℝ)-1) ((n*s+m*(e-s))/(m*(e-s))) + 5*r*e/m +
    (2+4*e/m+extensionConstant r)*s/e)*T
  rw [add_mul _ (extensionConstant r),add_div _ (extensionConstant r*s)]
  linarith only [h₂,hd,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 5*(r:ℝ)*e/m)]

/-- Finite comparison at a prescribed high-degree threshold. See `thm:finite`. -/
theorem finiteComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (H : Finset V) (s e γ : ℝ) (hr : 2 ≤ r) (hm : r < H.card)
    (hs : 0 < s) (he : s < e) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ)) (hl : ∀ i ∉ H, (G.degree i : ℝ) ≤ e)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let n := (Fintype.card V:ℝ)
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (s*γ / (n*finiteLoss r n H.card s e)) := by
  have hr' : 0 < r := by omega
  have hn := hm.trans_le (card_le_univ H)
  have hn' : (0:ℝ) < Fintype.card V := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hm' : (0:ℝ) < H.card := by exact_mod_cast Nat.zero_lt_of_lt hm
  have hN : (0:ℝ) < (layer V r).card := by
    rw [layer,card_powersetCard,card_univ]
    exact_mod_cast Nat.choose_pos hn.le
  dsimp only
  intro f
  let z := (∑ A ∈ layer V r, f A) / (layer V r).card
  let g := fun A => f A - z
  let a := (∑ i ∈ H, siteMean r g i) / H.card
  have hz : ∑ A ∈ layer V r, g A = 0 := by
    unfold g
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hN.ne').symm
  have ha : ∑ i ∈ H, siteMean r g i = H.card * a := (mul_div_cancel₀ _ hm'.ne').symm
  obtain ⟨m,hconc⟩ := concentration G r g H e γ hr' hm (hs.trans he) hH hγ hw
  have hmss := highMass G r g H e γ (Nat.zero_lt_of_lt hm) (hs.trans he) hH hl hγ hw
  have hpr := projectionBound G r g H s e γ a hr' hn hz ha hs he.le hd hH hγ hw
  have hst := scalar r g H a m hr hn hz ha
  let Y := (r:ℝ)*(layer V r).card*a^2
  have hs1 := scale_pos r hr' hn
  have hbound : exclusionCost G r g 0 ≤
      Fintype.card V*finiteLoss r (Fintype.card V) H.card s e * (exclusionEnergy G r g/(s*γ)) := by
    refine combine_mass r _ H.card s e γ (∑ A ∈ layer V r, g A ^ 2) _ Y
      ((H.card:ℝ)/Fintype.card V * ∑ A ∈ layer V r, ((A ∩ H).card:ℝ) * g A ^ 2)
      _ _ _ hn' hm' (by exact_mod_cast card_le_univ H) hs he hγ hs1
      (scale_le_one r hr' hn) (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hN.le) (sq_nonneg a)) (sum_nonneg fun _ _ => sq_nonneg _) ?_ ?_ hconc hmss
    · dsimp only at hpr
      unfold Y
      convert hpr using 1
      ring
    · dsimp only at hst
      unfold Y
      convert hst using 1
      ring
  have hp := finiteLoss_pos r (Fintype.card V) H.card s e hr hm' hs he
  have hg : exclusionCost G r g 0 = exclusionCost G r f z := by
    simp only [exclusionCost,g,sub_zero]
  have hE : exclusionEnergy G r g = exclusionEnergy G r f := exclusion_shift ..
  rw [hg,hE,← mul_div_assoc] at hbound
  refine ⟨z,?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos hn' hp)).mpr
  linarith only [(le_div_iff₀ (mul_pos hs hγ)).mp hbound]

lemma weaken_exclusion {G : SimpleGraph V} {r : ℕ} {a b : ℝ} (hab : a ≤ b)
    (h : Controls (exclusionCost G r) (exclusionEnergy G r) b) :
    Controls (exclusionCost G r) (exclusionEnergy G r) a := by
  intro f
  obtain ⟨c,hc⟩ := h f
  refine ⟨c,le_trans (mul_le_mul_of_nonneg_right hab ?_) hc⟩
  exact sum_nonneg fun _ _ => mul_nonneg
    (sum_nonneg fun i _ => Nat.cast_nonneg (G.degree i)) (sq_nonneg _)

lemma wideComparison (G : SimpleGraph V) (r : ℕ) (s γ : ℝ)
    (hr : 0 < r) (hn : r < Fintype.card V)
    (hs : 0 < s) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (max (s*γ/(r*Fintype.card V)) (s*γ/(averageDegree G * (Real.sqrt r + harmonicFactor G s)^2))) := by
  refine meanComparison G r s γ (Fintype.card V) hr hn hs hd
    (by exact_mod_cast Nat.zero_lt_of_lt hn) ?_ hγ hw
  intro A hA
  have h := sum_le_sum (s := A) (fun i _ => degree_cap G i)
  rwa [sum_const,nsmul_eq_mul,mem_layer.mp hA] at h

private lemma lowLoss (b u n r : ℝ) (hn : 0 < n) (hr : 2 ≤ r)
    (hb : b ≤ n/8) (hu : 0 < u) (hu' : u ≤ 1) :
    b * (Real.sqrt r + u)^2 ≤ n*(r-1) := by
  have hroot := Real.one_le_sqrt.mpr (show 1 ≤ r by linarith only [hr])
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt r + u)
    (show Real.sqrt r + u ≤ 2 * Real.sqrt r by linarith only [hu',hroot]) 2
  rw [mul_pow, Real.sq_sqrt (by linarith only [hr])] at hsq
  apply le_trans (mul_le_mul hb hsq (sq_nonneg _) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hr hn.le]

private lemma highLoss (r : ℕ) (n m s e ρ : ℝ) (hr : 2 ≤ r) (hn : 0 < n)
    (hm : n/16 < m) (hs : 0 < s) (hs' : s ≤ e*ρ)
    (he : s < e) (he' : e = n*ρ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) :
    finiteLoss r n m s e ≤ (r:ℝ)-1+(18+80*r)*ρ+(6+extensionConstant r)*(s/e) := by
  have hm' : 0 < m := lt_trans (by positivity) hm
  have hne : n ≤ 16*m := by linarith only [hm]
  have hep := hs.trans he
  have he₁ : e ≤ 16*m*ρ := he'.le.trans (mul_le_mul_of_nonneg_right hne hρ.le)
  have he₂ : e ≤ m := by
    linarith only [he₁,mul_le_mul_of_nonneg_left hρ' hm'.le]
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : max ((r:ℝ)-1) ((n*s+m*(e-s))/(m*(e-s))) ≤ (r:ℝ)-1+18*ρ := by
    refine max_le (by linarith only [hρ]) (le_trans ?_ (show 1+18*ρ ≤ (r:ℝ)-1+18*ρ by
      linarith only [hr']))
    apply (div_le_iff₀ (mul_pos hm' (sub_pos.mpr he))).mpr
    have hse : s ≤ e/16 := by
      linarith only [hs',mul_le_mul_of_nonneg_left hρ' hep.le]
    linarith only [mul_le_mul_of_nonneg_left hs' hn.le,
      mul_le_mul_of_nonneg_right hne (mul_pos hep hρ).le,
      mul_le_mul_of_nonneg_left hse (mul_pos hm' hρ).le,
      show 0 ≤ m*e*ρ by positivity]
  have h₂ : 5*(r:ℝ)*e/m ≤ 80*r*ρ := by
    apply (div_le_iff₀ hm').mpr
    linarith only [mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg (α := ℝ) r)]
  have h₃ : (2+4*e/m+extensionConstant r)*s/e ≤ (6+extensionConstant r)*(s/e) := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ (div_pos hs hep).le
    have h : 4*e/m ≤ 4 := (div_le_iff₀ hm').mpr (by linarith only [he₂])
    linarith only [h]
  unfold finiteLoss
  linarith only [h₁,h₂,h₃]

lemma tunedComparison (G : SimpleGraph V) (r : ℕ) (s γ ρ : ℝ)
    (hr : 2 ≤ r) (hn : 16*r < Fintype.card V)
    (hs : 0 < s) (hs' : s ≤ Fintype.card V * ρ^2) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let n := (Fintype.card V:ℝ)
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (s*γ / (n*((r:ℝ)-1+(18+80*r)*ρ+(6+extensionConstant r)*(s/(n*ρ))))) := by
  let n := (Fintype.card V:ℝ)
  let e := n*ρ
  let H := univ.filter fun i : V => e ≤ (G.degree i : ℝ)
  have hn' : 0 < n := by unfold n; exact_mod_cast Nat.zero_lt_of_lt hn
  have he : 0 < e := mul_pos hn' hρ
  have hse : s ≤ e*ρ := by simpa only [e,mul_assoc,sq] using hs'
  have hse' : s < e := hse.trans_lt (mul_lt_of_lt_one_right he (by linarith only [hρ']))
  have hl (i) (hi : i ∉ H) : (G.degree i : ℝ) ≤ e :=
    le_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hH (i) (hi : i ∈ H) : e ≤ (G.degree i : ℝ) := (mem_filter.mp hi).2
  dsimp only
  by_cases hm : (H.card:ℝ) ≤ n/16
  · have hav := (average_split G H e hn' he hl).trans (show H.card+e ≤ n/8 by
      unfold e
      linarith only [hm,mul_le_mul_of_nonneg_left hρ' hn'.le])
    obtain ⟨hb,hu,_⟩ := parameters G s hn' hs hd
    have hlow := lowLoss _ _ _ _ hn' (by exact_mod_cast hr : (2:ℝ) ≤ r) hav hu
      (harmonicFactor_le_one G s hn' hs hd)
    have hc := extensionConstant_pos r hr
    refine weaken_exclusion ?_ (wideComparison G r s γ (by omega) (by omega) hs hd hγ hw)
    refine le_max_of_le_right (div_le_div_of_nonneg_left (mul_pos hs hγ).le (by positivity) ?_)
    apply le_trans hlow
    apply mul_le_mul_of_nonneg_left _ hn'.le
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (div_pos hs he).le))
  · have hm' := lt_of_not_ge hm
    have hrn : 16*(r:ℝ) < n := by unfold n; exact_mod_cast hn
    have hk : r < H.card := by exact_mod_cast show (r:ℝ) < H.card by linarith only [hrn,hm']
    have hb := highLoss r n H.card s e ρ hr hn' hm' hs hse hse' rfl hρ hρ'
    have hm₀ : 0 < (H.card:ℝ) := lt_trans (by positivity) hm'
    have hp := finiteLoss_pos r n H.card s e hr hm₀ hs hse'
    have h := finiteComparison G r H s e γ hr hk hs hse' hd hH hl hγ hw
    exact weaken_exclusion (div_le_div_of_nonneg_left (mul_pos hs hγ).le
      (mul_pos hn' hp) (mul_le_mul_of_nonneg_left hb hn'.le)) h

/-- Quantitative lower comparison for sparse prescribed minimum degree.
See `cor:quantitative`. -/
theorem quantitative {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ : ℝ) (hr : 2 ≤ r) (hn : 16*r < Fintype.card V)
    (hs : 0 < s) (hs' : s ≤ (Fintype.card V:ℝ)/256) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let n := (Fintype.card V:ℝ)
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (s*γ / (n*((r:ℝ)-1+(24+80*r+extensionConstant r)*Real.sqrt (s/n)))) := by
  let n := (Fintype.card V:ℝ)
  let ρ := Real.sqrt (s/n)
  have hn' : 0 < n := by unfold n; exact_mod_cast Nat.zero_lt_of_lt hn
  have hρ : 0 < ρ := Real.sqrt_pos_of_pos (div_pos hs hn')
  have hρ' : ρ ≤ 1/16 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hn').mpr ?_⟩
    change s ≤ n/256 at hs'
    linarith only [hs']
  have heq : s = n*ρ^2 := by
    rw [show ρ^2 = _ from Real.sq_sqrt (div_pos hs hn').le,mul_div_cancel₀ _ hn'.ne']
  have h := tunedComparison G r s γ ρ hr hn hs heq.le hd hρ hρ' hγ hw
  have ht : s/(n*ρ) = ρ := (div_eq_iff (mul_pos hn' hρ).ne').mpr (heq.trans (by ring))
  dsimp only at h ⊢
  change Controls _ _ (s*γ/(n*((r:ℝ)-1+(18+80*r)*ρ+(6+extensionConstant r)*(s/(n*ρ))))) at h
  rw [ht,show (r:ℝ)-1+(18+80*r)*ρ+(6+extensionConstant r)*ρ =
    (r:ℝ)-1+(24+80*r+extensionConstant r)*ρ by ring] at h
  exact h

end Pendant
