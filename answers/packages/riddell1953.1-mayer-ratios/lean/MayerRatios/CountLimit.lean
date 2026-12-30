module

public import MayerRatios.CountTilt

@[expose] public section

namespace MayerRatios.Counts

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {Q : ℕ → ℕ → ℝ} {a t : ℕ → ℝ} {γ b y c : ℝ}

def Profiles (Q : ℕ → ℕ → ℝ) (a t : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s →
    Tendsto (fun j => Real.log (grand (Q j) (s*t j)) / a j
      - s*t j + 3 * Real.log (s*t j) + 3) atTop (𝓝 γ)

lemma Profiles.rescale (h : Profiles Q a t γ) (hc : 0 < c) :
    Profiles Q a (fun j => c*t j) γ := by
  intro s hs
  simpa only [mul_assoc] using h (s*c) (mul_pos hs hc)

lemma Profiles.limit (h : Profiles Q a t γ) (ht : Tendsto t atTop atTop) (hc : 0 < c) :
    Tendsto (fun j => tilt (Q j) (a j) (t j) c) atTop (𝓝 (-3 * Real.log c)) := by
  have h₁ := h 1 zero_lt_one
  simp only [one_mul] at h₁
  have h₂ := ((h c hc).sub h₁).sub_const (3 * Real.log c)
  rw [sub_self,zero_sub,neg_mul] at *
  refine h₂.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
  dsimp only [tilt]
  rw [Real.log_mul hc.ne' hj.ne',sub_div]
  ring

lemma cost_pos (hy : 0 < y) (hne : y ≠ 3) : 0 < cost y := by
  have h := Real.log_lt_sub_one_of_pos (by positivity : 0 < y / 3) (by intro he; apply hne; linarith)
  rw [cost]
  linarith

lemma parameter (hy : 0 < y) :
    (1-3/y)*y - (-3 * Real.log (3/y)) = cost y := by
  rw [show 3/y = (y/3)⁻¹ by rw [inv_div],Real.log_inv,inv_div,cost]
  field_simp

lemma small (hb : 0 ≤ b) : ∃ x : ℝ, 0 < x ∧ x < 3 ∧ b < cost x := by
  let u := -b - 2
  have hu : u < 0 := by unfold u; linarith
  have he := Real.exp_pos u
  refine ⟨3*Real.exp u,by positivity,?_,?_⟩
  · linarith only [Real.exp_lt_one_iff.mpr hu]
  rw [cost,mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0),Real.log_exp]
  unfold u at *
  linarith

lemma large (hb : 0 ≤ b) : ∃ x : ℝ, 3 < x ∧ b < cost x := by
  let x := 3*b+12
  have hx : 3 < x := by unfold x; linarith
  have hx' : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x/6)
  rw [show x/6 = x/3/2 by ring,Real.log_div (by positivity) (by norm_num)] at h
  refine ⟨x,hx,?_⟩
  rw [cost]
  unfold x at *
  linarith only [h,hb,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma thresholds {F : Set ℝ} (hF : IsClosed F) (hb : 0 ≤ b)
    (h : ∀ x ∈ F, 0 < x → b < cost x) :
    ∃ l u, 0 < l ∧ l < 3 ∧ 3 < u ∧ b < cost l ∧ b < cost u ∧ F ⊆ Set.Iic l ∪ Set.Ici u := by
  have hm : (3:ℝ) ∉ F := by
    intro hx
    have h' := h 3 hx (by norm_num)
    norm_num [cost] at h'
    exact (not_lt.mpr hb) h'
  have left : ∃ l, 0 < l ∧ l < 3 ∧ b < cost l ∧ ∀ x ∈ F, x ≤ 3 → x ≤ l := by
    obtain ⟨l,hl,hl',hlc⟩ := small hb
    by_cases hn : (F ∩ Set.Icc l 3).Nonempty
    · have he : BddAbove (F ∩ Set.Icc l 3) := ⟨3,fun _ hx => hx.2.2⟩
      obtain ⟨hf,h₁,h₂⟩ := (hF.inter isClosed_Icc).csSup_mem hn he
      have hp := hl.trans_le h₁
      refine ⟨_,hp,h₂.lt_of_ne (by intro eq; exact hm (eq ▸ hf)),h _ hf hp,fun x hx hx' => ?_⟩
      rcases le_total x l with hx₁|hx₁
      · exact hx₁.trans h₁
      exact le_csSup he ⟨hx,hx₁,hx'⟩
    exact ⟨l,hl,hl',hlc,fun x hx hx' => le_of_not_gt fun hx₁ => hn ⟨x,hx,hx₁.le,hx'⟩⟩
  have right : ∃ u, 3 < u ∧ b < cost u ∧ ∀ x ∈ F, 3 ≤ x → u ≤ x := by
    by_cases hn : (F ∩ Set.Ici 3).Nonempty
    · have he : BddBelow (F ∩ Set.Ici 3) := ⟨3,fun _ hx => hx.2⟩
      obtain ⟨hf,h₁⟩ := (hF.inter isClosed_Ici).csInf_mem hn he
      have hu : 3 < sInf (F ∩ Set.Ici 3) :=
        lt_of_le_of_ne h₁ (by intro eq; exact hm (eq ▸ hf))
      exact ⟨_,hu,h _ hf (by linarith),fun x hx hx' => csInf_le he ⟨hx,hx'⟩⟩
    obtain ⟨u,hu,hc⟩ := large hb
    exact ⟨u,hu,hc,fun x hx hx' => (hn ⟨x,hx,hx'⟩).elim⟩
  obtain ⟨l,hl,hl',hlc,h₁⟩ := left
  obtain ⟨u,hu,huc,h₂⟩ := right
  exact ⟨l,u,hl,hl',hu,hlc,huc,fun x hx => (le_total x 3).imp (h₁ _ hx) (h₂ _ hx)⟩

end
end MayerRatios.Counts
