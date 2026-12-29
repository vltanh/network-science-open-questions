module

public import LastCycles.Dynamics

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

variable {W B : ℝ → ℝ} {K δ : ℝ}

/-- Uniform first-order control on a closed exposure interval. -/
structure Modulus (K S η δ : ℝ) (W B : ℝ → ℝ) : Prop where
  positive : 0 < δ
  small : δ ≤ 1
  square : δ ≤ η^2
  scale : δ ≤ η
  change : ∀ x h, 0 ≤ x → x ≤ S → 0 ≤ h → h ≤ δ → |W (x+h) - W x| ≤ η
  slope : ∀ x h, 0 ≤ x → x ≤ S → 0 < h → h ≤ δ →
    |W (x+h)-W x - h*(K * W x - B x)| ≤ h*η

lemma cont_close {g : ℝ → ℝ} (hg : Continuous g) (S : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ x h, 0 ≤ x → x ≤ S → 0 ≤ h → h ≤ δ →
        |g (x+h)-g x| ≤ η := by
  have hh := (isCompact_Icc (a:=(0:ℝ)) (b:=S+1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨δ,hδ,hs⟩ := Metric.uniformContinuousOn_iff.mp hh η hη
  refine ⟨min (δ/2) 1,by positivity,min_le_right _ _,fun x h hx he hh ht => ?_⟩
  have h₁ := ht.trans (min_le_left _ _)
  have h₂ := ht.trans (min_le_right _ _)
  have hd : dist (x+h) x < δ := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hh]; linarith
  rw [← Real.dist_eq]
  exact (hs _ ⟨add_nonneg hx hh,by linarith⟩ _ ⟨hx,by linarith⟩ hd).le

lemma modulus_exists (hW : Continuous W) (hb : Continuous B) (S : ℝ)
    (hd : ∀ x, HasDerivAt W (K * W x - B x) x) (hη : 0 < η) :
    ∃ δ : ℝ, Modulus K S η δ W B := by
  let g := fun t => K * W t - B t
  have hg : Continuous g := (continuous_const.mul hW).sub hb
  obtain ⟨p,hp,hp',hp''⟩ := cont_close hW S hη
  obtain ⟨q,hq,_,hq'⟩ := cont_close hg S hη
  let δ := min p (min q (min η (η^2)))
  have h₁ : δ ≤ p := min_le_left _ _
  have h₂ : δ ≤ min q (min η (η^2)) := min_le_right _ _
  have h₃ := h₂.trans (min_le_right _ _)
  refine ⟨δ,by unfold δ; positivity,h₁.trans hp',h₃.trans (min_le_right _ _),
    h₃.trans (min_le_left _ _),fun x h hx he hh ht =>
      hp'' x h hx he hh (ht.trans h₁),?_⟩
  intro x h hx he hh ht
  obtain ⟨u,hu,hw⟩ := exists_hasDerivAt_eq_slope W g (lt_add_of_pos_right x hh)
    hW.continuousOn (fun t _ => hd t)
  rw [add_sub_cancel_left,eq_div_iff hh.ne',mul_comm] at hw
  have hz := hq' x (u-x) hx he (sub_nonneg.mpr hu.1.le)
    ((show u-x ≤ h by linarith [hu.2]).trans (ht.trans (h₂.trans (min_le_left _ _))))
  rw [add_sub_cancel] at hz
  rw [← hw,← mul_sub,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left hz hh.le

def testError (d : ℕ) (m a b S C : ℝ) :=
  1 + velocity d m a b + C * linearCost d m a b S

lemma testError_one (d : ℕ) (hm : 0 ≤ m) (ha : 0 ≤ x) (hb : 0 ≤ h) (S : ℝ)
    (hC : 0 ≤ C) : 1 ≤ testError d m x h S C := by
  unfold testError velocity linearCost slack deathError
  have := coeff_nonneg d S
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma scalar_weight {a b r z p g L J H : ℝ}
    (hh : 0 < h) (ha : |a| ≤ C) (hb : |b-a| ≤ η)
    (hr : |b-a-h*(K*a-r)| ≤ h*η) (hp : 0 ≤ p) (hn : η*p ≤ H)
    (hv : η*|g| ≤ J*H) (hl : |g - (-K*p+z)| ≤ L*H) :
    |h*r*p + b*(p+h*g) - a*p - h*a*z| ≤ h * (1+J+C*L) * H := by
  have h₁ : |(b-a-h*(K*a-r))*p| ≤ h*H := by
    rw [abs_mul,abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_right hr hp).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn hh.le
  have h₂ : |h*(b-a)*g| ≤ h*(J*H) := by
    rw [abs_mul,abs_mul,abs_of_pos hh,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hb (abs_nonneg g)).trans hv) hh.le
  have h₃ : |h*a*(g-(-K*p+z))| ≤ h*(C*(L*H)) := by
    rw [abs_mul,abs_mul,abs_of_pos hh,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ha hl (abs_nonneg _) ((abs_nonneg _).trans ha)) hh.le
  obtain ⟨h₁,h₁'⟩ := abs_le.mp h₁
  obtain ⟨h₂,h₂'⟩ := abs_le.mp h₂
  obtain ⟨h₃,h₃'⟩ := abs_le.mp h₃
  rw [abs_le]
  constructor <;> linarith

lemma weighted_step (s : Bulk d i m G) (he : oriented E) (q : A → ℕ) (f : A ↪ V)
    (hx : 0 ≤ x) (hS : x ≤ S) (hη : 0 < η) (hs : stepSize d G ≤ δ)
    (hw : Modulus (#(charged q)) S η δ W B) (hC : |W x| ≤ C) :
    |stepSize d G * B x * reward d E q f G +
       mean d G (fun J => W (x+stepSize d G) * reward d E q f J) -
       W x * reward d E q f G - stepSize d G * W x * inlet d E q f G x| ≤
      stepSize d G * testError d m (sizeR A) (#E) S C * fund E f d η G x := by
  have hm := s.posM
  have hn := hη.trans_le (weight_le hη d G x)
  have ha : 0 ≤ sizeR A := by unfold sizeR; positivity
  have hv : 0 ≤ velocity d m (sizeR A) (#E) := by
    unfold velocity slack deathError; positivity
  rw [mean_scale d G _ (reward d E q f),mean_drift s.toStage,testError]
  refine scalar_weight s.step hC (hw.change _ _ hx hS s.step.le hs)
    (hw.slope _ _ hx hS s.step hs) (reward_nonneg _ _ _ _ _) ?_ ?_
      (linear_error s he q f hx hS hη (hs.trans hw.scale))
  · rw [fund,mul_comm]
    exact mul_le_mul (reward_le s (Subset.refl E) _ _) (weight_le hη _ _ _)
      hη.le (boost_pos s _ _).le
  rw [fund,← mul_assoc,mul_comm η]
  exact mul_le_mul (reward_velocity s he q f) (weight_le hη _ _ _)
    hη.le (mul_nonneg hv (boost_pos s _ _).le)

end LastCycles
