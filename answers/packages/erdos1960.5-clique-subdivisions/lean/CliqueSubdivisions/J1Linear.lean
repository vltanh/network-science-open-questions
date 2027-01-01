module

public import CliqueSubdivisions.J1Base

@[expose] public section

namespace CliqueSubdivisions.Arrival.TimeChange

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {r k : ℕ} {T ε a b u : ℝ} {x y : ℝ → Fin r → ℕ}

/-- Extend the map from the left of a to b using the unique positive affine slope. -/
private lemma extend (φ : ℝ ≃o ℝ) {c : ℝ} (hab : a < b) (hac : φ a < c)
    (ha : |φ a - a| ≤ ε) (hb : |c - b| ≤ ε) :
    ∃ ψ : ℝ ≃o ℝ, (∀ u ≤ a, ψ u = φ u) ∧ ψ b = c ∧
      ∀ u ∈ Set.Icc a b, |ψ u - u| ≤ ε := by
  let m := (c-φ a)/(b-a)
  have hm : 0 < m := div_pos (sub_pos.mpr hac) (sub_pos.mpr hab)
  have he : φ a + m*(b-a) = c := by
    unfold m
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  let f (u : ℝ) := if u ≤ a then φ u else φ a + m*(u-a)
  have hs : StrictMono f := by
    intro u v huv
    by_cases hv : v ≤ a
    · simpa only [f,ite_eq_left hv,ite_eq_left (huv.le.trans hv)] using φ.strictMono huv
    by_cases hu : u ≤ a
    · simp only [f,ite_eq_right hv,ite_eq_left hu]
      exact (φ.monotone hu).trans_lt
        (lt_add_of_pos_right _ (mul_pos hm (sub_pos.mpr (lt_of_not_ge hv))))
    simp only [f,ite_eq_right hv,ite_eq_right hu]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right huv a) hm) _
  have hf : Function.Surjective f := by
    intro v
    rcases le_or_gt v (φ a) with hv|hv
    · obtain ⟨u,rfl⟩ := φ.surjective v
      exact ⟨u,ite_eq_left (φ.le_iff_le.mp hv)⟩
    let u := a + (v-φ a)/m
    have hu : a < u := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hv) hm)
    refine ⟨u,?_⟩
    simp only [f,ite_eq_right hu.not_ge,u,add_sub_cancel_left,mul_div_cancel₀ _ hm.ne']
    ring
  refine ⟨StrictMono.orderIsoOfSurjective f hs hf, fun _ hu => ite_eq_left hu,?_,?_⟩
  · change f b = c
    simpa only [f,ite_eq_right hab.not_ge] using he
  intro u hu
  change |f u-u| ≤ ε
  rcases hu.1.eq_or_lt with rfl|hu'
  · exact (by simpa only [f,ite_eq_left le_rfl] using ha)
  rw [show f u = φ a + m*(u-a) from ite_eq_right hu'.not_ge]
  rcases le_total m 1 with hl|hl
  · apply abs_le.mpr
    have h₁ := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hu.1)
    have h₂ := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hu.2)
    constructor <;> linarith only [h₁,h₂,he,(abs_le.mp ha).2,(abs_le.mp hb).1]
  apply abs_le.mpr
  have h₁ := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hu.1)
  have h₂ := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hu.2)
  constructor <;> linarith only [h₁,h₂,he,(abs_le.mp ha).1,(abs_le.mp hb).2]

/-- Interpolate increasing knot lists by a global order isomorphism. -/
lemma interpolate {p q : Fin (k+1) → ℝ} (hp : StrictMono p) (hq : StrictMono q)
    (h₀ : p 0 = q 0) (hε : 0 ≤ ε) (hc : ∀ i, |q i - p i| ≤ ε) :
    ∃ φ : ℝ ≃o ℝ, (∀ u ≤ p 0, φ u = u) ∧ (∀ i, φ (p i) = q i) ∧
      ∀ u ≤ p (Fin.last k), |φ u-u| ≤ ε := by
  have h : ∀ i, ∃ φ : ℝ ≃o ℝ, (∀ u ≤ p 0, φ u = u) ∧ (∀ j ≤ i, φ (p j) = q j) ∧
      ∀ u ≤ p i, |φ u-u| ≤ ε := by
    refine Fin.induction ?_ ?_
    · refine ⟨OrderIso.refl ℝ,fun _ _ => rfl,?_,?_⟩
      · intro j hj
        rw [le_antisymm hj (Fin.zero_le _)]
        exact h₀
      intro u _
      simpa using hε
    intro i hi
    obtain ⟨φ,hl,hv,hb⟩ := hi
    have he := hv i.castSucc le_rfl
    obtain ⟨ψ,hm,hs,ha⟩ := extend φ (hp (Fin.castSucc_lt_succ (i:=i)))
      (he.trans_lt (hq Fin.castSucc_lt_succ)) (hb _ le_rfl) (hc i.succ)
    refine ⟨ψ,?_,?_,?_⟩
    · intro u hu
      exact (hm u (hu.trans (hp.monotone (Fin.zero_le _)))).trans (hl u hu)
    · intro j hj
      rcases hj.eq_or_lt with rfl|hj'
      · exact hs
      have hj'' := Fin.le_castSucc_iff.mpr hj'
      exact (hm _ (hp.monotone hj'')).trans (hv _ hj'')
    intro u hu
    rcases le_total u (p i.castSucc) with h₁|h₁
    · rw [hm u h₁]
      exact hb u h₁
    exact ha _ ⟨h₁,hu⟩
  obtain ⟨φ,hl,hv,hb⟩ := h (Fin.last k)
  exact ⟨φ,hl,fun i => hv i (Fin.le_last i),hb⟩

end

end CliqueSubdivisions.Arrival.TimeChange
