module

public import Pendant.Weighted
public import Pendant.Refinement

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

private lemma vertex_lower (G : SimpleGraph V) (s : ℝ) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (f : V → ℝ) (c : ℝ) : s * vertexCounting f c ≤ vertexCost G f c := by
  unfold vertexCounting vertexCost
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

lemma parameters (G : SimpleGraph V) (s : ℝ)
    (hn : 0 < (Fintype.card V : ℝ)) (hs : 0 < s) (hd : ∀ i, s ≤ (G.degree i : ℝ)) :
    0 < averageDegree G ∧ 0 < harmonicFactor G s ∧
    (∑ i, (G.degree i : ℝ)) = Fintype.card V * averageDegree G ∧
    s * (∑ i, (G.degree i : ℝ)⁻¹) = Fintype.card V * harmonicFactor G s ^ 2 := by
  have hn' : (univ : Finset V).Nonempty := by
    rw [← card_pos,card_univ]
    exact_mod_cast hn
  have hb := sum_pos (s := univ) (fun i _ => hs.trans_le (hd i)) hn'
  have hu := sum_pos (s := univ) (fun i _ => inv_pos.mpr (hs.trans_le (hd i))) hn'
  unfold averageDegree harmonicFactor
  refine ⟨div_pos hb hn, Real.sqrt_pos_of_pos (div_pos (mul_pos hs hu) hn), ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hn.ne']
  · rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hn.ne']

lemma harmonicFactor_le_one (G : SimpleGraph V) (s : ℝ)
    (hn : 0 < (Fintype.card V : ℝ)) (hs : 0 < s) (hd : ∀ i, s ≤ (G.degree i : ℝ)) :
    harmonicFactor G s ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  apply (div_le_one hn).mpr
  rw [mul_sum]
  calc
    _ ≤ ∑ _ : V, (1:ℝ) := sum_le_sum fun i _ => by
      rw [← div_eq_mul_inv]
      exact (div_le_one (hs.trans_le (hd i))).mpr (hd i)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]

private lemma center_cost (f : Finset V → ℝ) (r : ℕ) (hn : r < Fintype.card V) (c : ℝ) :
    ∃ a : ℝ, (∑ A ∈ layer V r, (f A - a)^2) ≤ exclusionCounting r f c := by
  let L := layer V r
  have hp : (0:ℝ) < L.card := by
    unfold L layer
    rw [card_powersetCard, card_univ]
    exact_mod_cast Nat.choose_pos hn.le
  let a := (∑ A ∈ L, f A) / (L.card : ℝ)
  have hz : ∑ A ∈ L, (f A - a) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hp.ne').symm
  refine ⟨a, ?_⟩
  have he : ∑ A ∈ L, (f A-c)^2 = (∑ A ∈ L, (f A-a)^2) +
      (∑ A ∈ L, (a-c)^2) + (∑ A ∈ L, (f A-a)) * (2*(a-c)) := by
    rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hz,zero_mul,add_zero] at he
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq he.symm

variable [DecidableEq V]

lemma exclusion_shift (G : SimpleGraph V) (r : ℕ) (f : Finset V → ℝ) (a : ℝ) :
    exclusionEnergy G r (fun A => f A - a) = exclusionEnergy G r f := by
  simp only [exclusionEnergy,moveEnergy,sub_sub_sub_cancel_right]

private lemma assemble (G : SimpleGraph V) (r : ℕ) (s γ P : ℝ) (hn : r < Fintype.card V)
    (hP : 0 < P) (hs : 0 < s) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ)
    (hr : 0 < r)
    (hbound : ∀ (g : V → ℝ) (a c E : ℝ), (∑ i, g i) = Fintype.card V * a →
      (∑ i, (G.degree i : ℝ) * (g i - c)) = 0 →
      s*γ*(∑ i, g i^2) ≤ r*E → γ*vertexCost G g c ≤ E →
      s*γ*(∑ i, (G.degree i : ℝ)*g i^2) ≤ P*E) :
    Controls (exclusionCost G r) (exclusionEnergy G r) (s*γ/P) := by
  have hunit : Controls vertexCounting (vertexEnergy G) (s*γ) := by
    intro g
    obtain ⟨c,hc⟩ := hw g
    refine ⟨c, le_trans ?_ hc⟩
    rw [mul_comm s, mul_assoc]
    exact mul_le_mul_of_nonneg_left (vertex_lower G s hd g c) hγ.le
  intro f
  obtain ⟨e,he⟩ := (countingComparison G r hr hn _).mp hunit f
  obtain ⟨m,hm⟩ := center_cost f r hn e
  let F := fun A => f A - m
  let g := tagged r F
  let E := exclusionEnergy G r f
  obtain ⟨henergy,hnorm,hmass⟩ := occupation G r F
  rw [exclusion_shift] at henergy
  have hnorm' : s*γ*(∑ i, g i^2) ≤ r*E := by
    rw [show (∑ i, g i^2) = _ from hnorm, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hm (mul_pos hs hγ).le).trans he) (by positivity)
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  obtain ⟨hb,_,hvol,_⟩ := parameters G s hp hs hd
  have hv : 0 < ∑ i, (G.degree i : ℝ) := hvol.symm ▸ mul_pos hp hb
  let a := (∑ i, g i) / (Fintype.card V : ℝ)
  let c := (∑ i, (G.degree i : ℝ) * g i) / ∑ i, (G.degree i : ℝ)
  have ha : (∑ i, g i) = Fintype.card V * a := (mul_div_cancel₀ _ hp.ne').symm
  have hc : ∑ i, (G.degree i : ℝ) * (g i - c) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hv.ne').symm
  obtain ⟨e',he'⟩ := hw g
  have hmin : vertexCost G g c ≤ vertexCost G g e' := by
    rw [vertexCost,vertexCost,quadratic_center _ g c e' hc]
    exact le_add_of_nonneg_right (mul_nonneg hv.le (sq_nonneg _))
  have hpi := (mul_le_mul_of_nonneg_left hmin hγ.le).trans (he'.trans henergy)
  have h := hbound g a c E ha hc hnorm' hpi
  rw [show (∑ i, (G.degree i : ℝ) * g i ^ 2) = _ from hmass] at h
  have hcst : exclusionCost G r F 0 = exclusionCost G r f m := by
    simp only [exclusionCost, F, sub_zero]
  rw [hcst] at h
  refine ⟨m, ?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hP).mpr
  exact h.trans_eq (mul_comm _ _)

/-- Maximum occupied degree and mean degree comparisons. See `thm:mean`. -/
theorem meanComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ D : ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hs : 0 < s) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hD : 0 < D) (hm : ∀ A ∈ layer V r, occupiedDegree G A ≤ r*D)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (max (s*γ/(r*D)) (s*γ/(averageDegree G * (Real.sqrt r + harmonicFactor G s)^2))) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  obtain ⟨hb,hu,hvol,hrec⟩ := parameters G s hp hs hd
  rcases max_choice (s*γ/(r*D))
      (s*γ/(averageDegree G * (Real.sqrt r + harmonicFactor G s)^2)) with h|h
  · rw [h]
    apply transfer (vertexCost G) vertexCounting (vertexEnergy G)
      (exclusionCost G r) (exclusionCounting r) (exclusionEnergy G r) s (r*D) γ
      hγ.le hs.le (mul_pos hr' hD) (vertex_lower G s hd) ?_ (fun a => (countingComparison G r hr hn a).mp) hw
    intro f c
    unfold exclusionCost exclusionCounting
    rw [mul_sum]
    exact sum_le_sum fun A hA => mul_le_mul_of_nonneg_right (hm A hA) (sq_nonneg _)
  · rw [h]
    apply assemble G r s γ _ hn (by positivity) hs hd hγ hw hr
    intro g a c E ha hc hL hP
    exact moment (fun i => (G.degree i : ℝ)) g _ _ _ a c _ _ γ E rfl hp hb
      (fun i => hs.trans_le (hd i)) hvol ha hc hs (Real.sqrt_pos_of_pos hr') hu hγ hrec
      (by rwa [Real.sq_sqrt hr'.le]) hP

/-- A degree comparison exact for regular graphs. See `thm:refined`. -/
theorem refinedComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s M γ : ℝ) (hr : 2 ≤ r) (hn : r < Fintype.card V)
    (hs : 0 < s) (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hM : ∀ i, (G.degree i : ℝ) ≤ M)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r) (s*γ / refinedDenominator G s M r) := by
  have hn' := Nat.zero_lt_of_lt hn
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn'
  obtain ⟨hb,_,hvol,hrec⟩ := parameters G s hp hs hd
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn'
  have hP : 0 < refinedDenominator G s M r := by
    unfold refinedDenominator
    positivity
  apply assemble G r s γ _ hn hP hs hd hγ hw (by omega)
  intro g a c E ha hc hL hpi
  exact refinedMoment (fun j => (G.degree j : ℝ)) g _ _ _ M a c _ γ r E rfl hp hb
    (fun j => hs.trans_le (hd j)) hM hvol ha hc hs ((hd i).trans (hM i)) hγ
    (by exact_mod_cast hr) hrec hL hpi

/-- The comparison has factor one in the regular case. See `cor:regular`. -/
theorem regularComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (d γ : ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hd : 0 < d) (hreg : ∀ i, (G.degree i : ℝ) = d) :
    refinedDenominator G d d r = r*d ∧
      (Controls (vertexCost G) (vertexEnergy G) γ ↔
        Controls (exclusionCost G r) (exclusionEnergy G r) (γ / r)) := by
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  constructor
  · have hb : averageDegree G = d := by
      simp only [averageDegree, hreg, sum_const, card_univ, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ hp.ne'
    have hu : harmonicFactor G d = 1 := by
      simp only [harmonicFactor, hreg, sum_const, card_univ, nsmul_eq_mul]
      rw [mul_left_comm, mul_inv_cancel₀ hd.ne', mul_one, div_self hp.ne', Real.sqrt_one]
    rw [refinedDenominator,spread,hb,hu,div_self hd.ne',one_pow,sub_self,Real.sqrt_zero,
      add_zero,Real.sq_sqrt (sub_nonneg.mpr hr')]
    ring
  · have hv (f : V → ℝ) (c : ℝ) : γ * vertexCost G f c = γ*d*vertexCounting f c := by
      simp only [vertexCost,hreg,vertexCounting,← mul_sum,mul_assoc]
    have hE (f : Finset V → ℝ) (c : ℝ) :
        γ / (r:ℝ) * exclusionCost G r f c = γ*d*exclusionCounting r f c := by
      have hcost : exclusionCost G r f c = (r:ℝ)*d*exclusionCounting r f c := by
        unfold exclusionCost exclusionCounting occupiedDegree
        rw [mul_sum]
        exact sum_congr rfl fun A hA => by simp only [hreg,sum_const,nsmul_eq_mul,mem_layer.mp hA]
      have hrp : 0 < (r:ℝ) := by exact_mod_cast hr
      rw [hcost]
      field_simp
    simp only [Controls,hv,hE]
    exact countingComparison G r hr hn (γ*d)

end Pendant
