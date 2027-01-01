module

public import Pendant.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant.FiniteChain

variable {X : Type} (S : Finset X) (w : X → ℝ) (P : (X → ℝ) → X → ℝ)

def meanSum (f : X → ℝ) := ∑ i ∈ S, w i * f i
def mass (f : X → ℝ) (c : ℝ) := ∑ i ∈ S, w i * (f i - c)^2
def shifted (b : ℝ) (f g : X → ℝ) :=
  ∑ i ∈ S, w i * g i * (f i - P f i - b*f i)

def line (f g : X → ℝ) (z : ℝ) := fun i => f i + z * g i

lemma symmetry (rev : reversible S w P) (b : ℝ) (f g : X → ℝ) :
    shifted S w P b f g = shifted S w P b g f := by
  have rep (u v : X → ℝ) : shifted S w P b u v =
      (∑ i ∈ S, (1-b)*w i*u i*v i) - ∑ i ∈ S, w i*v i*P u i := by
    rw [shifted,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [rep,rep,rev.2.2 f g]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma add_right (b : ℝ) (f g h : X → ℝ) (z : ℝ) :
    shifted S w P b f (line g h z) = shifted S w P b f g + z*shifted S w P b f h := by
  rw [shifted,shifted,shifted,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold line; ring

lemma add_both (rev : reversible S w P) (b : ℝ) (f g : X → ℝ) (z : ℝ) :
    shifted S w P b (line f g z) (line f g z) =
      shifted S w P b f f + 2*z*shifted S w P b f g + z^2*shifted S w P b g g := by
  rw [add_right,symmetry S w P rev b _ f,symmetry S w P rev b _ g,
    add_right,add_right,symmetry S w P rev b g f]
  ring

lemma constantRight (rev : reversible S w P) (b : ℝ) (f : X → ℝ) :
    shifted S w P b f (fun _ => 1) = -b*meanSum S w f := by
  rw [symmetry S w P rev,shifted,meanSum,mul_sum]
  exact sum_congr rfl fun i hi => by rw [(rev.1 i hi).2]; ring

lemma mean_add (f g : X → ℝ) (z : ℝ) :
    meanSum S w (line f g z) = meanSum S w f + z * meanSum S w g := by
  rw [meanSum,meanSum,meanSum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold line; ring

lemma unit_sphere {f : X → ℝ} (h : mass S w f 0 = 1) (hc : meanSum S w f = 0)
    (c : ℝ) : mass S w f c = 1 + c^2*(∑ i ∈ S, w i) := by
  calc
    _ = mass S w f 0 - 2*c*meanSum S w f + c^2*(∑ i ∈ S, w i) := by
      rw [mass,mass,meanSum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h,hc]; ring

lemma coefficient (b : ℝ) (f : X → ℝ) :
    shifted S w P b f f = shifted S w P 0 f f - b*mass S w f 0 := by
  rw [shifted,shifted,mass,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

private def rescale (f : X → ℝ) (c : ℝ) : X → ℝ :=
  fun i => if i ∈ S then c*f i else 0

private lemma scale_eq (f : X → ℝ) (c : ℝ) :
    mass S w (rescale S f c) 0 = c^2*mass S w f 0 ∧
    meanSum S w (rescale S f c) = c*meanSum S w f := by
  constructor
  · rw [mass,mass,mul_sum]
    exact sum_congr rfl fun i hi => by simp only [rescale,hi,↓reduceIte]; ring
  · rw [meanSum,meanSum,mul_sum]
    exact sum_congr rfl fun i hi => by simp only [rescale,hi,↓reduceIte]; ring

private lemma scale_form (rev : reversible S w P) (f : X → ℝ) (c : ℝ) :
    shifted S w P 0 (rescale S f c) (rescale S f c) = c^2 * shifted S w P 0 f f := by
  have h (g : X → ℝ) : shifted S w P 0 g (rescale S f c) = c * shifted S w P 0 g f := by
    rw [shifted,shifted,mul_sum]
    exact sum_congr rfl fun i hi => by simp only [rescale,hi,↓reduceIte]; ring
  rw [h,symmetry S w P rev _ _ f,h,sq,mul_assoc]

private lemma normalize (hw : ∀ i ∈ S, 1 ≤ w i) (f : X → ℝ)
    (hm : 0 < mass S w f 0) (hc : meanSum S w f = 0) :
    ∃ c : ℝ, c^2 * mass S w f 0 = 1 ∧
      rescale S f c ∈ Set.Icc (fun _ => -1) (fun _ => 1) ∧
      mass S w (rescale S f c) 0 = 1 ∧ meanSum S w (rescale S f c) = 0 := by
  let c := 1 / Real.sqrt (mass S w f 0)
  have ht : c^2 * mass S w f 0 = 1 := by
    unfold c
    rw [div_pow,one_pow,Real.sq_sqrt hm.le,one_div,inv_mul_cancel₀ hm.ne']
  have h := scale_eq S w f c
  rw [ht,hc,mul_zero] at h
  have bound (i : X) : -1 ≤ rescale S f c i ∧ rescale S f c i ≤ 1 := by
    by_cases hi : i ∈ S
    · have h₀ : (rescale S f c i)^2 ≤ mass S w (rescale S f c) 0 := by
        simp only [mass,sub_zero]
        exact (le_mul_of_one_le_left (sq_nonneg _) (hw i hi)).trans
          (single_le_sum (fun j hj =>
            mul_nonneg (zero_le_one.trans (hw j hj)) (sq_nonneg (rescale S f c j))) hi)
      rw [h.1] at h₀
      constructor <;> nlinarith only [h₀]
    · simp [rescale,hi]
  exact ⟨c,ht,⟨fun i => (bound i).1,fun i => (bound i).2⟩,h⟩

private lemma test (hn : S.Nontrivial) (hw : ∀ i ∈ S, 1 ≤ w i) :
    ∃ f : X → ℝ, 0 < mass S w f 0 ∧ meanSum S w f = 0 := by
  obtain ⟨x,hx,y,hy,hne⟩ := hn
  change x ∈ S at hx
  change y ∈ S at hy
  let f := fun i => (if i = x then w y else 0) - (if i = y then w x else 0)
  have hp (i) (hi : i ∈ S) : 0 < w i := lt_of_lt_of_le zero_lt_one (hw i hi)
  refine ⟨f,?_,?_⟩
  · have h : 0 < w x * (f x - 0)^2 := by
      simp only [f,ite_eq_right hne,sub_zero]
      exact mul_pos (hp x hx) (pow_pos (hp y hy) _)
    apply h.trans_le
    exact single_le_sum (fun i hi => mul_nonneg (hp i hi).le (sq_nonneg (f i - 0))) hx
  · simp only [meanSum,f,mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',hx,hy,↓reduceIte]
    ring

lemma minimize [Fintype X] (hn : S.Nontrivial) (hw : ∀ i ∈ S, 1 ≤ w i)
    (rev : reversible S w P) (he : ∀ f, 0 ≤ shifted S w P 0 f f)
    (continuous : Continuous (fun f => shifted S w P 0 f f)) :
    ∃ u : X → ℝ, mass S w u 0 = 1 ∧ meanSum S w u = 0 ∧
      ∀ f, meanSum S w f = 0 → shifted S w P 0 u u * mass S w f 0 ≤ shifted S w P 0 f f := by
  let D := Set.Icc (fun _ : X => (-1:ℝ)) (fun _ => 1) ∩
    {f | mass S w f 0 = 1} ∩ {f | meanSum S w f = 0}
  have h₁ : Continuous (fun f => mass S w f 0) := by
    simp only [mass,sub_zero]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul ((continuous_apply i).pow 2))
  have h₂ : Continuous (fun f => meanSum S w f) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have hD : IsCompact D := (isCompact_Icc.inter_right
    (isClosed_eq h₁ continuous_const)).inter_right (isClosed_eq h₂ continuous_const)
  have ne : D.Nonempty := by
    obtain ⟨g,hg,hg'⟩ := test S w hn hw
    obtain ⟨c,_,hbox,hu,hc⟩ := normalize S w hw g hg hg'
    exact ⟨rescale S g c, ⟨hbox,hu⟩,hc⟩
  obtain ⟨u,hu,hmin⟩ := hD.exists_isMinOn ne continuous.continuousOn
  refine ⟨u,hu.1.2,hu.2,?_⟩
  intro f hc
  rcases lt_or_ge 0 (mass S w f 0) with hp|hp
  · obtain ⟨c,ht,hbox,hu',hc'⟩ := normalize S w hw f hp hc
    have h : shifted S w P 0 u u ≤ shifted S w P 0 (rescale S f c) (rescale S f c) :=
      hmin ⟨⟨hbox,hu'⟩,hc'⟩
    rw [scale_form S w P rev] at h
    have g := mul_le_mul_of_nonneg_right h hp.le
    rwa [mul_right_comm (c^2),ht,one_mul] at g
  exact (mul_nonpos_of_nonneg_of_nonpos (he u) hp).trans (he f)


private lemma center_eq {f : X → ℝ} (h : meanSum S w f = 0) (b : ℝ)
    (rev : reversible S w P)
    (h₀ : shifted S w P b f f = 0)
    (hm : ∀ g, meanSum S w g = 0 → 0 ≤ shifted S w P b g g) (g : X → ℝ)
    (hg : meanSum S w g = 0) : shifted S w P b f g = 0 := by
  have hp (z : ℝ) : 0 ≤ shifted S w P b g g + 2*z*shifted S w P b f g := by
    have h' := hm (line g f z) (by rw [mean_add,h,hg]; ring)
    rwa [add_both S w P rev,symmetry S w P rev b g f,h₀,mul_zero,add_zero] at h'
  by_contra hh
  let z := -(1+shifted S w P b g g)/(2*shifted S w P b f g)
  have hx : 2*z*shifted S w P b f g = -(1+shifted S w P b g g) := by
    unfold z
    field_simp
  have hz := hp z
  rw [hx] at hz
  linarith only [hz]

private lemma centered (ht : 0 < ∑ i ∈ S, w i) (g : X → ℝ) :
    ∃ c : ℝ, meanSum S w (line g (fun _ => 1) c) = 0 := by
  refine ⟨-meanSum S w g / (∑ i ∈ S, w i),?_⟩
  rw [mean_add,show meanSum S w (fun _ => 1) = ∑ i ∈ S, w i by simp [meanSum],
    div_mul_cancel₀ _ ht.ne',add_neg_cancel]

private lemma eigenEquation (rev : reversible S w P) (ht : 0 < ∑ i ∈ S, w i)
    (b : ℝ) (f : X → ℝ) (h : meanSum S w f = 0)
    (h₀ : shifted S w P b f f = 0)
    (hm : ∀ g, meanSum S w g = 0 → 0 ≤ shifted S w P b g g) :
    ∀ i ∈ S, P f i = (1-b)*f i := by
  intro i hi
  let g := fun j => if j = i then (1:ℝ) else 0
  obtain ⟨c,hc⟩ := centered S w ht g
  have t := center_eq S w P h b rev h₀ hm _ hc
  rw [add_right,constantRight S w P rev,h,mul_zero,mul_zero,add_zero] at t
  have y : w i * (f i - P f i - b*f i) = 0 := by
    simpa only [shifted,g,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,sum_ite_eq',hi,↓reduceIte]
      using t
  linarith only [(mul_eq_zero.mp y).resolve_left (rev.1 i hi).1.ne']

lemma identify [Fintype X] (hn : S.Nontrivial) (hw : ∀ i ∈ S, 1 ≤ w i)
    (rev : reversible S w P) (E : (X → ℝ) → ℝ) (he : ∀ f, 0 ≤ E f)
    (continuous : Continuous E) (hE : ∀ f, E f = shifted S w P 0 f f) :
    ∃ b : ℝ, 0 ≤ b ∧ second S w P (1-b) ∧ (∀ a, Controls (mass S w) E a ↔ a ≤ b) := by
  have ht : 0 < ∑ i ∈ S, w i := sum_pos (fun i hi => (rev.1 i hi).1) hn.nonempty
  have he' : ∀ f, 0 ≤ shifted S w P 0 f f := fun f => hE f ▸ he f
  have c : Continuous (fun f => shifted S w P 0 f f) := (funext hE : E = _) ▸ continuous
  obtain ⟨u,hu,h₁,hbest⟩ := minimize S w P hn hw rev he' c
  let b := shifted S w P 0 u u
  have hmin (g : X → ℝ) (hg : meanSum S w g = 0) : 0 ≤ shifted S w P b g g := by
    rw [coefficient]
    exact sub_nonneg.mpr (hbest g hg)
  have eq := eigenEquation S w P rev ht b u h₁ (by rw [coefficient,hu,mul_one]; exact sub_self _)
    hmin
  refine ⟨b,he' u,⟨⟨u,h₁,by simpa only [mass,sub_zero] using hu,eq⟩,?_⟩,?_⟩
  · intro a ha
    obtain ⟨g,hc,hN,hP⟩ := ha
    have h : mass S w g 0 = 1 := by simpa only [mass,sub_zero] using hN
    have h₀ : shifted S w P 0 g g = 1-a := by
      calc
        _ = (1-a) * ∑ i ∈ S, w i*g i^2 := by
          rw [shifted,mul_sum]
          exact sum_congr rfl fun i hi => by rw [hP i hi]; ring
        _ = _ := by rw [hN,mul_one]
    have hm := hbest g hc
    rw [h,h₀,mul_one] at hm
    unfold b
    linarith only [hm]
  intro a
  constructor
  · intro h
    obtain ⟨t,hg⟩ := h u
    rw [unit_sphere S w hu h₁,hE] at hg
    rcases le_total a 0 with ha|ha
    · exact ha.trans (he' u)
    have h₀ : 1 ≤ 1+t^2*∑ i ∈ S,w i := le_add_of_nonneg_right (by positivity)
    exact (le_mul_of_one_le_right ha h₀).trans hg
  intro ha g
  obtain ⟨t,ht'⟩ := centered S w ht g
  have h := hbest _ ht'
  have hm : mass S w (line g (fun _ => 1) t) 0 = mass S w g (-t) := by
    simp [mass,line,sub_neg_eq_add]
  rw [add_both S w P rev,constantRight S w P rev,constantRight S w P rev,hm] at h
  simp only [neg_zero,zero_mul,mul_zero,add_zero] at h
  refine ⟨-t,?_⟩
  rw [hE]
  exact (mul_le_mul_of_nonneg_right ha (sum_nonneg (fun i hi =>
    mul_nonneg (rev.1 i hi).1.le (sq_nonneg (g i- -t))))).trans h

end Pendant.FiniteChain
