module

public import CutAdvice.Families

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutAdvice

variable {V : Type} [Fintype V]

/-- A feasible flow can use all added paths. See `lem:lift`. -/
theorem lift (I : Type) [Fintype I] (w r : I → I → ℝ) (x y f g h : I → ℝ)
    (z v D : ℝ) (hf : feasible w x y z r f g v)
    (hh : ∀ i, 0 ≤ h i) (hd : 0 ≤ D) :
    feasible w (x+h) (y+h) (z+D) r (f+h) (g+h) (v+D) ∧
    value (f+h) (v+D) = value f v + (D+∑ i, h i) := by
  obtain ⟨hs,hr,hb,hv,ha,ht⟩ := hf
  have hadd : ∀ a b c : ℝ, |a| ≤ b → 0 ≤ c → |a+c| ≤ b+c := by
    intro a b c hab hc
    rw [abs_le] at hab ⊢
    constructor <;> linarith
  refine ⟨⟨hs,hr,?_,hadd _ _ _ hv hd,fun i => hadd _ _ _ (ha i) (hh i),
    fun i => hadd _ _ _ (ht i) (hh i)⟩,?_⟩
  · intro i
    simp [hb i]
  · simp only [value, Pi.add_apply, sum_add_distrib]
    ring

private theorem vanish {I : Type} (S : Finset I) (r : I → I → ℝ) (hs : skew r) :
    ∑ i ∈ S, ∑ j ∈ S, r i j = 0 := by
  have h : ∑ i ∈ S, ∑ j ∈ S, r i j = -∑ i ∈ S, ∑ j ∈ S, r i j := calc
    _ = ∑ i ∈ S, ∑ j ∈ S, -r j i :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => hs i j
    _ = _ := by simp only [sum_neg_distrib]; rw [sum_comm]
  linarith

/-- Total signed inflow equals total signed outflow. See `lem:sink`. -/
theorem sinkValue (I : Type) [Fintype I] (r : I → I → ℝ) (f g : I → ℝ)
    (hs : skew r) (hb : balanced f g r) : ∑ i, f i = ∑ i, g i := by
  have h := vanish univ r hs
  unfold balanced at hb
  simp only [hb, sum_sub_distrib] at h
  linarith

/-- Reaching a star upper bound saturates every incident edge. See `lem:tight`. -/
theorem tightStar (I : Type) [Fintype I] (x f : I → ℝ) (z v : ℝ)
    (hz : |v| ≤ z) (hf : ∀ i, |f i| ≤ x i) (ht : value x z ≤ value f v) :
    v = z ∧ f = x := by
  have h : ∀ i ∈ (univ : Finset I), f i ≤ x i :=
    fun i _ => (abs_le.mp (hf i)).2
  have hs := sum_le_sum h
  have hv := (abs_le.mp hz).2
  unfold value at ht
  have he : ∑ i, f i = ∑ i, x i := by linarith
  exact ⟨by linarith, funext fun i => (sum_eq_sum_iff_of_le h).mp he i (mem_univ i)⟩

end CutAdvice
