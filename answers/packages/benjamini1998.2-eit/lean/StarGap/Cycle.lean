module

public import StarGap.CycleDefs
public import StarGap.Signed

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

/-- Summing alternating signs over all supersets leaves only the full cycle. See `eq:cycle`. -/
theorem parityCover {E : Type} (C F : Finset E) (hF : F ⊆ C) :
    ∑ T ∈ C.powerset, parity C T * hit (F ⊆ T) = hit (F = C) := by
  let g : E → ℝ := fun v => if v ∈ F then 0 else -1
  calc
    _ = ∑ S ∈ C.powerset, (∏ _ ∈ S, (1:ℝ)) * ∏ v ∈ C \ S, g v := by
      refine sum_congr rfl fun S hS => ?_
      by_cases h : F ⊆ S
      · have hg : ∏ v ∈ C \ S, g v = (-1:ℝ)^(#C-#S) := by
          rw [← card_sdiff_of_subset (mem_powerset.mp hS), ← prod_const]
          refine prod_congr rfl fun v hv => ite_eq_right ?_
          exact fun hv' => (mem_sdiff.mp hv).2 (h hv')
        rw [hit_true h, mul_one, prod_const_one, one_mul, hg, parity]
      · obtain ⟨v, hv, hv'⟩ := not_subset.mp h
        rw [hit_false h, mul_zero, prod_eq_zero (mem_sdiff.mpr ⟨hF hv, hv'⟩)
          (show g v = 0 from ite_eq_left hv), mul_zero]
    _ = ∏ v ∈ C, (1 + g v) := (prod_add _ _ _).symm
    _ = _ := by
      by_cases h : F = C
      · subst F
        rw [hit_true rfl]
        exact prod_eq_one fun v hv => by simp [g, hv]
      · have hn : ¬ C ⊆ F := fun he => h (Subset.antisymm hF he)
        obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
        rw [hit_false h]
        exact prod_eq_zero hv (by simp [g, hv'])

variable {E Ω : Type} {C : Finset E} {S : Finset Ω} {w : Ω → ℝ}
    {Q : Finset E → Ω → Prop}

theorem extract_score (hq : ∀ T ∈ C.powerset, 0 < eventMass S w (Q T))
    (f : Ω → ℝ) (g : Finset E → ℝ)
    (h : ∀ T ∈ C.powerset, ∀ x ∈ S, Q T x → f x = g T) :
    (∑ x ∈ S, w x * f x * cycleScore C S w Q x) =
      ∑ T ∈ C.powerset, parity C T * g T := by
  simp only [cycleScore, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  calc
    _ = eventMass S w (Q T) * (parity C T * g T / eventMass S w (Q T)) := by
      rw [eventMass, sum_mul]
      refine sum_congr rfl fun x hx => ?_
      by_cases hq' : Q T x
      · rw [h T hT x hx hq']
        ring
      · simp [hq']
    _ = _ := mul_div_cancel₀ _ (hq T hT).ne'

theorem score_mean (hC : C.Nonempty)
    (hq : ∀ T ∈ C.powerset, 0 < eventMass S w (Q T)) :
    (∑ x ∈ S, w x * cycleScore C S w Q x) = 0 := by
  have h := extract_score hq (fun _ => 1) (fun T => hit (∅ ⊆ T))
    (fun _ _ _ _ _ => by simp)
  rw [parityCover C ∅ (empty_subset _), hit_false (Ne.symm hC.ne_empty)] at h
  simpa using h

theorem score_path {P : Ω → Prop} (hq : ∀ T ∈ C.powerset, 0 < eventMass S w (Q T))
    (hp : cyclePath C S Q P) :
    (∑ x ∈ S, w x * hit (P x) * cycleScore C S w Q x) = 0 := by
  rcases hp with h|⟨F,_,hf,h⟩
  · have hz := extract_score hq (fun x => hit (P x)) (fun _ => 0)
      (fun T hT x hx hq' => hit_false (h T hT x hx hq'))
    simpa using hz
  · have he := extract_score hq (fun x => hit (P x)) (fun T => hit (F ⊆ T))
      (fun T hT x hx hq' => by rw [h T hT x hx hq'])
    rw [he, parityCover C F hf.1, hit_false (ne_of_ssubset hf)]

theorem score_exit {A : Ω → Prop} (hq : ∀ T ∈ C.powerset, 0 < eventMass S w (Q T))
    (ha : cycleExit C S Q A) :
    (∑ x ∈ S, w x * hit (A x) * cycleScore C S w Q x) = -1 := by
  obtain ⟨F,G,hf,hg,hfg,h⟩ := ha
  have he := extract_score hq (fun x => hit (A x))
    (fun T => hit (F ⊆ T) + hit (G ⊆ T) - hit (C ⊆ T)) (by
      intro T hT x hx hq'
      rw [h T hT x hx hq', ← hfg, union_subset_iff]
      by_cases hF : F ⊆ T <;> by_cases hG : G ⊆ T <;> simp [hF, hG])
  rw [he]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [parityCover C F hf.1, parityCover C G hg.1, parityCover C C (Subset.refl C),
    hit_false (ne_of_ssubset hf), hit_false (ne_of_ssubset hg), hit_true rfl]
  ring

theorem outside_empty {P : Ω → Prop} (hp : cyclePath C S Q P)
    {x : Ω} (hx : x ∈ S) (hp' : P x) : ¬ Q ∅ x := by
  intro hq
  have he := mem_powerset.mpr (empty_subset C)
  rcases hp with h|⟨F,hF,_,h⟩
  · exact h _ he x hx hq hp'
  · exact hF.ne_empty (subset_empty.mp ((h _ he x hx hq).mp hp'))

theorem outside_exit {A : Ω → Prop} (hp : cycleExit C S Q A)
    {x : Ω} (hx : x ∈ S) (hp' : A x) : ¬ Q ∅ x := by
  obtain ⟨F,G,hf,hg,hfg,h⟩ := hp
  intro hq
  rcases (h ∅ (mem_powerset.mpr (empty_subset C)) x hx hq).mp hp' with hF|hG
  · rw [subset_empty.mp hF, empty_union] at hfg
    exact (ne_of_ssubset hg) hfg
  · rw [subset_empty.mp hG, union_empty] at hfg
    exact (ne_of_ssubset hf) hfg

theorem squareTilt_total {H : Ω → ℝ} {A : Ω → Prop} (δ : ℝ)
    (hn : ∑ x ∈ S, w x = 1) (ha : 0 < eventMass S w A)
    (hz : ∑ x ∈ S, w x * H x = 0) :
    ∑ x ∈ S, squareTilt S w H A δ x = 1 := by
  let v := ∑ x ∈ S, w x * (H x)^2
  let c := δ^2 * v / eventMass S w A
  have hcv : c * eventMass S w A = δ^2*v := div_mul_cancel₀ _ ha.ne'
  calc
    _ = ∑ x ∈ S, (w x + (2*δ)*(w x * H x) + δ^2*(w x*(H x)^2)
        - c * (w x * hit (A x))) := by
      refine sum_congr rfl fun x _ => ?_
      unfold squareTilt c v
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, hn, hz]
      unfold eventMass at hcv
      unfold v at hcv
      linarith

theorem tilt_interval (H : Ω → ℝ) {A : Ω → Prop} (hw : ∀ x ∈ S, 0 ≤ w x)
    (ha : 0 < eventMass S w A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      (∀ x ∈ S, 0 ≤ squareTilt S w H A δ x ∧ 0 < 1+δ*H x) ∧
        δ * (∑ y ∈ S, w y * (H y)^2) ≤ 1 := by
  let M := 1 + ∑ x ∈ S, |H x|
  let v := ∑ x ∈ S, w x * (H x)^2
  let q := eventMass S w A
  have hM : 0 < M := by unfold M; positivity
  have hv : 0 ≤ v := sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  have hq : 0 < q := ha
  let ε := min (1/(2*M)) (min (1/(1+v)) (q/4))
  have he : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ε,he,?_⟩
  intro δ hd hd'
  have hd₁ : δ * (2*M) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (hd'.trans (min_le_left _ _))
  have hd₂ : δ * (1+v) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (hd'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd₃ : δ ≤ q/4 := hd'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdv : δ * v ≤ 1 := by linarith only [hd₂, hd]
  refine ⟨?_, hdv⟩
  intro x hx
  have hmx : -M ≤ H x := by
    have hsum := single_le_sum (s := S) (f := fun y => |H y|)
      (fun y _ => abs_nonneg _) hx
    unfold M
    linarith only [hsum, neg_abs_le (H x)]
  have hhalf : 1/2 ≤ 1+δ*H x := by
    linarith only [mul_le_mul_of_nonneg_left hmx hd.le, hd₁]
  refine ⟨mul_nonneg (hw x hx) (sub_nonneg.mpr ?_), by linarith⟩
  calc
    δ^2*v*hit (A x)/q ≤ 1/4 := by
      apply (div_le_iff₀ hq).mpr
      calc
        _ ≤ δ^2*v := mul_le_of_le_one_right (by positivity) (hit_le_one _)
        _ ≤ δ := by linarith only [mul_le_mul_of_nonneg_left hdv hd.le]
        _ ≤ _ := by linarith only [hd₃]
    _ ≤ _ := by nlinarith only [hhalf, sq_nonneg (1+δ*H x - 1/2)]

theorem reweighted_mean {H : Ω → ℝ} {A P : Ω → Prop} {δ : ℝ}
    (hs : ∀ x ∈ S, 0 < 1+δ*H x)
    (hz : ∑ x ∈ S, w x * hit (P x) * H x = 0)
    (hp : ∀ x ∈ S, P x → ¬ A x) :
    (∑ x ∈ S, squareTilt S w H A δ x * reweight H δ P x) = eventMass S w P := by
  calc
    _ = ∑ x ∈ S, (w x * hit (P x) + δ * (w x * hit (P x) * H x)) := by
      refine sum_congr rfl fun x hx => ?_
      have h := hs x hx
      by_cases hp' : P x
      · simp only [squareTilt, reweight, hit_false (hp x hx hp'), mul_zero,
          zero_div, sub_zero]
        field_simp
      · simp [reweight, hp']
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, eventMass]

theorem reweighted_joint {H : Ω → ℝ} {A P R : Ω → Prop} {δ : ℝ}
    (hs : ∀ x ∈ S, 0 < 1+δ*H x) (hp : ∀ x ∈ S, P x → ¬ A x) :
    (∑ x ∈ S, squareTilt S w H A δ x * (reweight H δ P x * reweight H δ R x)) =
      eventMass S w (fun x => P x ∧ R x) := by
  refine sum_congr rfl fun x hx => ?_
  have h := hs x hx
  by_cases hp' : P x
  · simp only [squareTilt, reweight, hit_false (hp x hx hp'), mul_zero,
      zero_div, sub_zero, hp', true_and, hit_true]
    field_simp
  · simp [reweight, hp']

theorem reweighted_exit {H : Ω → ℝ} {A Z : Ω → Prop} {δ : ℝ}
    (hw : ∀ x ∈ S, 0 ≤ w x) (hd : 0 < δ)
    (hev : δ * (∑ y ∈ S, w y * (H y)^2) ≤ 1)
    (hz : ∑ x ∈ S, w x * hit (Z x) * H x = -1)
    (hp : ∀ x ∈ S, Z x → ¬ A x) :
    eventMass S (squareTilt S w H A δ) Z ≤ eventMass S w Z - δ := by
  calc
    _ ≤ ∑ x ∈ S, (w x * hit (Z x) + (2*δ) * (w x * hit (Z x) * H x)
        + δ^2 * (w x * (H x)^2)) := by
      refine sum_le_sum fun x hx => ?_
      by_cases hz' : Z x
      · simp only [squareTilt, hit_false (hp x hx hz'), mul_zero,
          zero_div, sub_zero, hit_true hz']
        exact le_of_eq (by ring)
      · simp only [hit_false hz', mul_zero, zero_mul, add_zero, zero_add]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg (hw x hx) (sq_nonneg _))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hz]
      unfold eventMass
      linarith only [mul_le_mul_of_nonneg_left hev hd.le]

/-- Simultaneous cycle variation for all nonempty path events and all exits.
Raw indicators keep their means and inner products under the reweighting. See `eq:cycle`. -/
theorem cycleVariation {E Ω : Type} (C : Finset E) (S : Finset Ω) (w : Ω → ℝ)
    (Q : Finset E → Ω → Prop) (hC : C.Nonempty)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1)
    (hq : ∀ T ∈ C.powerset, 0 < eventMass S w (Q T)) :
    let H := cycleScore C S w Q
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      let W := squareTilt S w H (Q ∅) δ
      (∀ x ∈ S, 0 ≤ W x ∧ 0 < 1+δ*H x) ∧ (∑ x ∈ S, W x = 1) ∧
      (∀ P R : Ω → Prop, cyclePath C S Q P → cyclePath C S Q R →
        (∑ x ∈ S, W x * reweight H δ P x) = eventMass S w P ∧
        (∑ x ∈ S, W x * (reweight H δ P x * reweight H δ R x)) =
          eventMass S w (fun x => P x ∧ R x)) ∧
      (∀ A : Ω → Prop, cycleExit C S Q A → eventMass S W A ≤ eventMass S w A - δ) ∧
      (∀ A : Ω → Prop, (∀ T ∈ C.powerset, ∀ x ∈ S, Q T x → ¬ A x) →
        eventMass S W A = eventMass S w A) := by
  let H := cycleScore C S w Q
  have hq₀ := hq ∅ (mem_powerset.mpr (empty_subset C))
  obtain ⟨ε,he,hε⟩ := tilt_interval H hw hq₀
  refine ⟨ε,he,?_⟩
  intro δ hd hd'
  obtain ⟨hs, hv⟩ := hε δ hd hd'
  have hpos : ∀ x ∈ S, 0 < 1+δ*H x := fun x hx => (hs x hx).2
  refine ⟨hs, squareTilt_total δ hn hq₀ (score_mean hC hq), ?_, ?_, ?_⟩
  · exact fun P _ hp _ =>
      ⟨reweighted_mean hpos (score_path hq hp) (fun _ hx => outside_empty hp hx),
        reweighted_joint hpos (fun _ hx => outside_empty hp hx)⟩
  · exact fun _ ha => reweighted_exit hw hd hv (score_exit hq ha)
      (fun _ hx => outside_exit ha hx)
  · intro A hA
    refine sum_congr rfl fun x hx => ?_
    by_cases h : A x
    · have hzero (T) (hT : T ∈ C.powerset) : ¬ Q T x := fun he => hA _ hT _ hx he h
      have heq : cycleScore C S w Q x = 0 :=
        sum_eq_zero fun T hT => by simp [hzero T hT]
      simp [squareTilt, heq, hzero ∅ (mem_powerset.mpr (empty_subset C))]
    · simp [h]

end StarGap
