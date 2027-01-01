module

public import Entrance.ForwardIntervals

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Forward

variable {f : ℝ → ℝ} {T : ℕ → ℝ} {k : ℕ → ℕ} {i : ℕ}

lemma distinct_bins (hT : Tendsto T atTop atTop) (hk : ∀ n, 0 < k n)
    (hm : Tendsto (fun n => T n/k n) atTop (𝓝 0))
    (z : Fin i → ℝ) (hz : ∀ j, 0 ≤ z j) (hi : Function.Injective z) :
    ∀ᶠ n in atTop, ∃ e : Fin i → Fin (k n), Function.Injective e ∧
      ∀ j, lower (T n) (k n) (e j) ≤ z j ∧ z j < levels (T n) (k n) (e j) := by
  have h₁ : ∀ᶠ n in atTop, ∀ j, z j < T n :=
    eventually_all.mpr fun j => hT.eventually (eventually_gt_atTop (z j))
  have h₂ : ∀ᶠ n in atTop, ∀ j l, j ≠ l → T n / k n < |z j-z l| := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases he : j = l
    · exact Eventually.of_forall fun _ h => (h he).elim
    exact (hm.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr (hi.ne he)))).mono
      fun _ h _ => h
  filter_upwards [h₁,h₂] with n hT' hm'
  choose e he he' using (fun j => level_exists (hk n) (hz j) (hT' j))
  refine ⟨e,?_,fun j => ⟨he j,he' j⟩⟩
  intro j l h
  by_contra hne
  have h₃ := he j
  have h₄ := he' j
  have h₅ := he' l
  rw [h] at h₃ h₄
  rw [levels_eq] at h₄ h₅
  exact (not_le.mpr (hm' j l hne)) (abs_le.mpr ⟨by linarith,by linarith [he l]⟩)

lemma covers_excursions (hf : RegularPath f) (hT : Tendsto T atTop atTop)
    (hk : ∀ n, 0 < k n) (hm : Tendsto (fun n => T n/k n) atTop (𝓝 0))
    {a b : Fin i → ℝ} (ha : Function.Injective a) (he : ∀ j, Excursion f (a j) (b j)) :
    ∀ᶠ n in atTop, ∃ e : Fin i → Fin (k n), Function.Injective e ∧
      ∀ j, b j - a j ≤ increment f (T n) (k n) (e j) := by
  have hi : Function.Injective (fun j => f (a j)) := by
    intro j l h
    exact ha (Excursion.level_injective hf (he j) (he l) h)
  filter_upwards [distinct_bins hT hk hm (fun j => f (a j))
    (fun j => Excursion.level_nonneg hf (he j)) hi] with n hn
  obtain ⟨e,hg,h⟩ := hn
  refine ⟨e,hg,fun j => ?_⟩
  obtain ⟨h₁,h₂⟩ := Excursion.passage_interval hf (he j) (h j).1 (h j).2
  rw [increment_eq hf]
  exact sub_le_sub h₂ h₁

lemma rank_of_excursions (hf : RegularPath f) (hT : Tendsto T atTop atTop)
    (hk : ∀ n, 0 < k n) (hm : Tendsto (fun n => T n/k n) atTop (𝓝 0))
    {z : MassSpace} (hz : Tendsto (fun n => sample (T n) (k n) (passage f)) atTop (𝓝 z))
    {r : ℝ} (hr : 0 < r) {a b : Fin (i+1) → ℝ} (ha : Function.Injective a)
    (he : ∀ j, Excursion f (a j) (b j) ∧ r < b j - a j) :
    r < z i := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun j => b j-a j) univ_nonempty
  obtain ⟨s,hrs,hs⟩ := exists_between (he j).2
  refine hrs.trans_le (ge_of_tendsto (sample_rank_limit hz i) ?_)
  filter_upwards [covers_excursions hf hT hk hm ha (fun j => (he j).1)] with n hn
  obtain ⟨e,hg,h⟩ := hn
  apply le_of_lt
  exact (ranked_above _ _ _ (hr.trans hrs).le).mpr
    ⟨e,hg,fun l => hs.trans_le ((hj l (mem_univ l)).trans (h l))⟩

end Forward

end Entrance
