module

public import Pendant.OneBody
public import Pendant.Slices
public import Pendant.Averaged
public import Pendant.Sharp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma remove_mean (G : SimpleGraph V) (r : ℕ) (w : Finset V → ℝ) (b : ℝ)
    (hr : 0 < r) (hn : r < Fintype.card V) (hd : ∀ i, 0 < (G.degree i:ℝ)) (hb : 0 < b)
    (hw : ∀ f, (∑ A ∈ layer V r, w A * f A) = 0 →
      b * exclusionCost G r f 0 ≤ exclusionEnergy G r f) :
    Controls (exclusionCost G r) (exclusionEnergy G r) b := by
  have h₀ : (∑ A ∈ layer V r, w A) ≠ 0 := by
    intro h
    have t := hw (fun _ => 1) (by simpa only [mul_one] using h)
    have hc : 0 < exclusionCost G r (fun _ => 1) 0 := by
      simp only [exclusionCost,sub_zero,one_pow,mul_one]
      apply sum_pos _ (powersetCard_nonempty.mpr (by rw [card_univ]; exact hn.le))
      intro A hA
      exact sum_pos (fun i _ => hd i) (card_pos.mp ((mem_layer.mp hA).symm ▸ hr))
    have he : exclusionEnergy G r (fun _ => 1) = 0 := by
      simp [exclusionEnergy,moveEnergy]
    exact (he ▸ t : b * exclusionCost G r (fun _ => 1) 0 ≤ 0).not_gt (mul_pos hb hc)
  intro f
  let c := (∑ A ∈ layer V r, w A * f A) / (∑ A ∈ layer V r, w A)
  have hc : ∑ A ∈ layer V r, w A * (f A - c) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    unfold c
    field_simp
    ring
  have h := hw (fun A => f A - c) hc
  rw [exclusion_shift] at h
  refine ⟨c,?_⟩
  simpa only [exclusionCost, sub_zero] using h

private lemma dense_errors (r : ℕ) (s ρ : ℝ) (hr : 2 ≤ r) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/16) (hs : 64*(r:ℝ)^4 ≤ s*ρ^2) :
    2*(r:ℝ) ≤ s ∧ 2*(extensionConstant r-1)/s ≤ ρ ∧
      ρ/r*((r:ℝ)-1) + (1+1/(ρ/r))*(2*((r:ℝ)-1)*r/s) ≤ 2*ρ := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr₁ : (1:ℝ) ≤ r := by linarith only [hr']
  have hr₀ : (0:ℝ) < r := by linarith only [hr']
  have hs₀ : 0 < s := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hs) (sq_nonneg _)
  have h₁ : ρ ≤ 1 := by linarith only [hρ']
  have h₂ : s*ρ^2 ≤ s*ρ := by
    rw [sq,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) h₁
  have h₃ : (r:ℝ) ≤ (r:ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hr₁ (show 1 ≤ 4 by norm_num)
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,h₂,h₃,mul_le_of_le_one_right hs₀.le h₁,hr₀]
  · apply (div_le_iff₀ hs₀).mpr
    linarith only [extension_bound r hr,hs,h₂,pow_nonneg hr₀.le 3,pow_nonneg hr₀.le 4]
  · have hx : ρ/r*((r:ℝ)-1) ≤ ρ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hr₀]
      linarith only [hρ]
    have hy : (1+1/(ρ/r))*(2*((r:ℝ)-1)*r/s) ≤ ρ := by
      have hw := mul_le_mul_of_nonneg_right (h₁.trans hr₁) (sq_nonneg (r:ℝ))
      have hz : (r:ℝ)^3 ≤ (r:ℝ)^4 := pow_le_pow_right₀ hr₁ (by decide)
      field_simp
      linarith only [hw,hz,hs,mul_pos hρ hr₀,sq_nonneg (r:ℝ),pow_nonneg hr₀.le 4]
    linarith only [hx,hy]

private lemma compensate (r M s ρ γ : ℝ) (hr : 2 ≤ r) (hm : 0 < M)
    (hs : 0 < s) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hγ : 0 < γ) :
    let τ := (1-4*ρ)*s/(s+(r-1)*M)
    let a := (1-τ)*s*γ
    let b := τ*γ*M
    0 < τ ∧ τ ≤ 1 ∧ 0 ≤ a-(r-1)*b-(a+b)*(2*ρ) := by
  have hr' : 1 ≤ r-1 := by linarith
  have h₁ : 0 < 1-4*ρ := by linarith only [hρ']
  have he : 0 < s+(r-1)*M := add_pos hs (mul_pos (by linarith) hm)
  let τ := (1-4*ρ)*s/(s+(r-1)*M)
  have ht : 0 < τ := div_pos (mul_pos h₁ hs) he
  have ht' : τ*(s+(r-1)*M) = (1-4*ρ)*s := div_mul_cancel₀ _ he.ne'
  have h₀ := mul_le_mul_of_nonneg_right hr' hm.le
  have hv : τ ≤ 1 := (div_le_iff₀ he).mpr (by linarith only [h₀,hm,mul_pos hρ hs])
  have hw : τ*M ≤ s := by
    linarith only [ht',mul_pos hρ hs,mul_pos ht hs,mul_le_mul_of_nonneg_left h₀ ht.le]
  have htot : (1-τ)*s*γ + τ*γ*M ≤ 2*s*γ := by
    linarith only [mul_le_mul_of_nonneg_right hw hγ.le,mul_pos (mul_pos ht hs) hγ]
  refine ⟨ht,hv,?_⟩
  change 0 ≤ (1-τ)*s*γ-(r-1)*(τ*γ*M)-((1-τ)*s*γ+τ*γ*M)*(2*ρ)
  linarith only [congrArg (fun z => z*γ) ht',mul_le_mul_of_nonneg_right htot hρ.le]

/-- Large minimum degree controls the loss in passing to the one-particle form.
See `thm:dense`. -/
theorem denseComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ ρ : ℝ) (hr : 2 ≤ r) (hn : r < Fintype.card V)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hs : 64*(r:ℝ)^4 ≤ s*ρ^2)
    (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r)
      ((1-4*ρ)/(1+ρ) * (s*γ/(s+((r:ℝ)-1)*(Fintype.card V-1:ℝ)))) := by
  let M := (Fintype.card V-1:ℝ)
  let τ := (1-4*ρ)*s/(s+((r:ℝ)-1)*M)
  let a := (1-τ)*s*γ
  let b := τ*γ*M
  let K := 2*((r:ℝ)-1)*r/s
  have hm : 0 < M := sub_pos.mpr (by exact_mod_cast show 1 < Fintype.card V by omega)
  obtain ⟨hs',hE,hK⟩ := dense_errors r s ρ hr hρ hρ' hs
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := by linarith only [hr']
  have hs₀ : 0 < s := by linarith only [hr',hs']
  obtain ⟨ht,ht',hc⟩ := compensate r M s ρ γ hr' hm hs₀ hρ hρ' hγ
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') hs₀.le) hγ.le
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg ht.le hγ.le) hm.le
  obtain ⟨u,hu,h⟩ := oneBody G s γ τ (by omega) hs₀.le hd hγ.le hw ht.le ht'
  rw [show (1-4*ρ)/(1+ρ) * (s*γ/(s+((r:ℝ)-1)*(Fintype.card V-1:ℝ))) =
      τ*γ/(1+ρ) from by unfold τ M; ring]
  refine remove_mean G r (fun A => ∏ i ∈ A, u i) _ (by omega) hn
    (fun i => hs₀.trans_le (hd i)) (div_pos (mul_pos ht hγ) (by positivity)) ?_
  intro f hf
  obtain ⟨g,hg,hnorm,hflow⟩ := averaged G r f s hr hs' hd
  have t := slices G r a b (τ*γ) (ρ/r) K u f g (by omega) ha hb (mul_pos ht hγ).le
    (by positivity) hu h hf (fun B _ => hg B) hnorm
  have hpen : 0 ≤ a-((r:ℝ)-1)*b-(a+b)*(ρ/r*((r:ℝ)-1)+(1+1/(ρ/r))*K) :=
    le_trans hc (sub_le_sub_left (mul_le_mul_of_nonneg_left hK (add_nonneg ha hb)) _)
  have he : 0 ≤ exclusionEnergy G r f := by
    have hh := total_flow G r f
    have hn₀ : 0 ≤ ∑ A ∈ layer V r, flow G f A :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => incoming_nonneg ..
    linarith only [hh,hn₀]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 1+ρ)).mpr
  exact ((le_add_of_nonneg_right (mul_nonneg hpen (sum_nonneg fun _ _ => sq_nonneg _))).trans
    (t.trans hflow)).trans ((mul_le_mul_of_nonneg_right (add_le_add_right hE 1) he).trans_eq
      (mul_comm _ _))

end Pendant
