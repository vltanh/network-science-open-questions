module

public import DisjointDensity.ProfileDefs
public import DisjointDensity.Inflate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {I U V : Type} [Fintype I] [Fintype V]

theorem shuffle_action (τ : Equiv.Perm I) (x : I → ℝ) (i : I) :
    action (shuffle τ) x i = x (τ i) := by
  classical
  simp [action, shuffle]

theorem shuffle_stochastic (τ : Equiv.Perm I) (h : Function.Involutive τ) :
    Stochastic (shuffle τ) := by
  refine ⟨fun i j => by unfold shuffle; split <;> norm_num, ?_, ?_⟩
  · intro i j
    have he : τ i = j ↔ τ j = i := by
      constructor
      · rintro rfl; exact h _
      · rintro e
        rw [← e, h]
    simp only [shuffle, he]
  · intro i
    simpa [action] using shuffle_action τ (fun _ => 1) i

theorem cloud_mem (v : I → U) (i : I) : i ∈ cloud v (v i) := by simp [cloud]

def cloudMean (v : I → U) (f : I → ℝ) (a : U) :=
  (∑ i ∈ cloud v a, f i) / (#(cloud v a) : ℝ)

theorem project_action (v : I → U) (f : I → ℝ) (i : I) :
    action (project v) f i = cloudMean v f (v i) := by
  unfold action project cloudMean
  simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum]
  unfold cloud
  ring

theorem project_stochastic (v : I → U) : Stochastic (project v) := by
  refine ⟨fun i j => by unfold project; split <;> positivity, ?_, ?_⟩
  · intro i j
    by_cases h : v i = v j
    · simp [project, h]
    · simp [project, h, Ne.symm h]
  · intro i
    have hp : (#(cloud v (v i)) : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨i, cloud_mem v i⟩).ne'
    simpa [action, cloudMean, hp] using project_action v (fun _ => 1) i

theorem cloudMean_mem (v : I → U) (X : Finset U) (i : I) :
    cloudMean v (fun j => mark X (v j)) (v i) = mark X (v i) := by
  have hp : (#(cloud v (v i)) : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨i, cloud_mem v i⟩).ne'
  unfold cloudMean
  rw [sum_congr rfl (fun j (hj : j ∈ cloud v (v i)) =>
    congrArg (mark X) (mem_filter.mp hj).2), sum_const, nsmul_eq_mul]
  field_simp

theorem cloudMean_box (v : I → U) (x : I → ℝ) (h : Box x) :
    Box (cloudMean v x) := by
  intro a
  let s := cloud v a
  by_cases hs : s = ∅
  · simp [cloudMean, show cloud v a = ∅ from hs]
  have hp : 0 < (#s : ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hs)
  refine ⟨div_nonneg (sum_nonneg fun i _ => (h i).1) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  simpa [s] using (sum_le_sum (s:=s) fun i _ => (h i).2)

theorem action_sub_one {H : Kernel I} (h : Stochastic H) (f : I → ℝ) (i : I) :
    action H (fun j => 1 - f j) i = 1 - action H f i := by
  simp only [action, mul_sub, mul_one, sum_sub_distrib, h.2.2]

variable [Fintype U]

theorem pushDarts (v : I → U) (τ : Equiv.Perm I) (f g : U → ℝ) :
    form (countDarts v τ) f g = ∑ i, f (v i) * g (v (τ i)) := by
  simp only [form, countDarts, sum_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (v i)]
  · rw [sum_eq_single (v (τ i))]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem form_projected (v : I → U) (τ : Equiv.Perm I) (x : I → ℝ) :
    form (threeStep (project v) (shuffle τ)) x (fun i => 1 - x i) =
      form (countDarts v τ) (cloudMean v x) (fun a => 1 - cloudMean v x a) := by
  rw [threeStep, left_compose (project_stochastic _), form_compose, form_action, pushDarts]
  simp only [shuffle_action, action_sub_one (project_stochastic _), project_action]

theorem projected_cut (v : I → U) (τ : Equiv.Perm I)
    (hl : ∀ i, v i ≠ v (τ i)) (γ : ℝ) (hc : MaxFraction v τ γ) :
    CutBound (threeStep (project v) (shuffle τ)) γ ∧
      ∃ S : Finset I, 2 * rectangle (threeStep (project v) (shuffle τ)) S Sᶜ =
        γ * Fintype.card I := by
  constructor
  · intro S
    rw [← form_mark, ← mark_compl, form_projected]
    have hd (a : U) : countDarts v τ a a = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases he : v i = a
      · have hn : v (τ i) ≠ a := fun h => hl i (he.trans h.symm)
        simp [hn]
      · simp [he]
    obtain ⟨X, hX⟩ := roundCut U (countDarts v τ) hd _
      (cloudMean_box v (mark S) (fun i => by by_cases hi : i ∈ S <;> simp [mark, hi]))
    linarith only [hX, hc.1 X]
  · obtain ⟨X,hX⟩ := hc.2
    let S := univ.filter fun i => v i ∈ X
    have hs : mark S = fun i => mark X (v i) := by ext i; simp [S, mark]
    refine ⟨S, ?_⟩
    rw [← form_mark, ← mark_compl, form_projected, hs, pushDarts]
    rw [← form_mark, ← mark_compl, pushDarts] at hX
    simpa only [cloudMean_mem] using hX

omit [Fintype U] in
theorem projected_zero (v : I → U) (τ : Equiv.Perm I)
    (hl : ∀ i, v i ≠ v (τ i)) (i : I) :
    threeStep (project v) (shuffle τ) i i = 0 := by
  change action (project v) (fun j => action (shuffle τ) (fun k => project v k i) j) i = 0
  simp only [shuffle_action]
  rw [action]
  apply sum_eq_zero
  intro j _
  by_cases h : v j = v i
  · have hn : v i ≠ v (τ j) := by rw [← h]; exact hl _
    simp [project, hn]
  · simp [project, h]

theorem three_stochastic {A B : Kernel V} (ha : Stochastic A) (hb : Stochastic B) :
    Stochastic (threeStep A B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact sum_nonneg fun k _ => mul_nonneg (ha.1 _ _)
      (sum_nonneg fun l _ => mul_nonneg (hb.1 _ _) (ha.1 _ _))
  · intro i j
    simp only [threeStep, compose, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [ha.2.1 i l, hb.2.1 l k, ha.2.1 k j]
    ring
  · intro i
    have he (C : Kernel V) (hc : Stochastic C) (p : V) :
        action C (fun _ => 1) p = 1 := by simp [action, hc.2.2]
    have hu := congrFun (action_compose A (compose B A) (fun _ => 1)) i
    have eA : action A (fun _ => 1) = (fun _ => 1) := funext (he A ha)
    have eB : action B (fun _ => 1) = (fun _ => 1) := funext (he B hb)
    rw [action_compose B, eA, eB, eA] at hu
    simpa [threeStep, action] using hu

end DisjointDensity
