module

public import CliqueSubdivisions.ArrivalLaw

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {m : ℕ} {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]

open Histogram

private lemma mass_restrict (D : Fin (m+1) → ℕ) {a : Fin (m+1) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (s : Finset (Fin (m+1) → ℕ))
    (E F : (Fin (m+1) → ℕ) → Prop)
    (h : ∀ z ∈ s, E (cumulative D z) → F (cumulative D z)) :
    arrivalMass D a E - arrivalMass D a F ≤ 1 - ∑ z ∈ s, poissonVector a z := by
  let f z := poissonVector a z - (eventWeight D a E z - eventWeight D a F z)
  have hf := (vector_sum a).summable.sub ((weight_sum ha D E).sub (weight_sum ha D F))
  have hp (z) : 0 ≤ f z := by
    have hE : eventWeight D a E z ≤ poissonVector a z := by
      unfold eventWeight
      split
      · exact le_rfl
      exact vector_nonneg ha _
    exact sub_nonneg.mpr (le_trans (sub_le_self _ (weight_nonneg ha D F z)) hE)
  have hu : (∑ z ∈ s, poissonVector a z) ≤ ∑' z, f z := by
    refine le_trans (sum_le_sum ?_) (hf.sum_le_tsum s (fun z _ => hp z))
    intro z hz
    change poissonVector a z ≤ f z
    apply le_sub_comm.mpr
    rw [sub_self]
    apply sub_nonpos.mpr
    by_cases he : E (cumulative D z)
    · simp only [eventWeight,ite_eq_left he,ite_eq_left (h z hz he),le_refl]
    simp only [eventWeight,ite_eq_right he]
    exact weight_nonneg ha D F z
  dsimp [f] at hu
  rw [(vector_sum a).summable.tsum_sub ((weight_sum ha D E).sub (weight_sum ha D F)),
    (vector_sum a).tsum_eq,(weight_sum ha D E).tsum_sub (weight_sum ha D F)] at hu
  exact le_sub_comm.mp hu

theorem pointwise_tv (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ)
    (w : ∀ n, Ω n → ℝ) (X : ∀ n, Ω n → Fin (m+1) → ℕ)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ n x, 0 ≤ w n x)
    (h : ∀ E : (Fin (m+1) → ℕ) → Prop,
      Tendsto (fun n => prob (w n) (fun x => E (X n x))) atTop (𝓝 (arrivalMass D a E)))
    (E : ℕ → (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n => prob (w n) (fun x => E n (X n x)) - arrivalMass D a (E n))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  have hv : Tendsto (fun t : Finset (Fin (m+1) → ℕ) => ∑ z ∈ t, poissonVector a z)
      atTop (𝓝 1) := vector_sum a
  obtain ⟨s, hs⟩ := (hv.eventually_const_lt (sub_lt_self 1 he)).exists
  have hs' : 1 - ∑ z ∈ s, poissonVector a z < ε/2 := sub_lt_comm.mp hs
  let U := s.image (cumulative D)
  let lower (t : Finset (Fin (m+1) → ℕ)) z := z ∈ t
  let upper (t : Finset (Fin (m+1) → ℕ)) z := z ∈ t ∨ z ∉ U
  have hv' : ∀ᶠ n in atTop, ∀ t ∈ U.powerset,
      arrivalMass D a (lower t) - ε/2 < prob (w n) (fun x => lower t (X n x)) ∧
      prob (w n) (fun x => upper t (X n x)) < arrivalMass D a (upper t) + ε/2 := by
    refine (eventually_all_finset _).mpr (fun t _ => ?_)
    exact ((h (lower t)).eventually_const_lt (sub_lt_self _ he)).and
      ((h (upper t)).eventually_lt_const (lt_add_of_pos_right _ he))
  filter_upwards [hv'] with n hn
  let t := U.filter (E n)
  obtain ⟨hl,hu⟩ := hn t (mem_powerset.mpr (filter_subset _ _))
  have hl' : ∀ z, lower t z → E n z := fun z hz => (mem_filter.mp hz).2
  have hu' : ∀ z, E n z → upper t z := fun z hz => or_iff_not_imp_right.mpr
    (fun h' => mem_filter.mpr ⟨not_not.mp h',hz⟩)
  have h₁ := hl.trans_le (prob_mono (hw n) (fun _ => hl' _))
  have h₂ := lt_of_le_of_lt (prob_mono (hw n) (fun _ => hu' _)) hu
  have h₃ := (mass_restrict D ha s (E n) (lower t) (fun z hz he =>
    mem_filter.mpr ⟨mem_image_of_mem _ hz,he⟩)).trans_lt hs'
  have h₄ := (mass_restrict D ha s (upper t) (E n) (fun z hz h' =>
    hl' _ (h'.resolve_right (not_not.mpr (mem_image_of_mem _ hz))))).trans_lt hs'
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.mpr ⟨by linarith only [h₁, h₃], by linarith only [h₂, h₄]⟩

theorem recurrence_tv (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ)
    (w : ∀ n, Ω n → ℝ) (X : ∀ n, Ω n → Fin (m+1) → ℕ)
    (hD : Monotone D) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ n x, 0 ≤ w n x) (hs : ∀ n, ∑ x, w n x = 1)
    (hm : ∀ n x i j, i ≤ j → D i = D j → X n x i ≤ X n x j)
    (ht : ∀ j, Last D j → ∀ b : ℕ, Tendsto (fun n =>
      prob (w n) (fun x => b ≤ X n x j))
      atTop (𝓝 (tail (∑ i ∈ group D j, a i) b)))
    (hr : Recurrence D a w X) (E : ℕ → (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n => prob (w n) (fun x => E n (X n x)) - arrivalMass D a (E n))
      atTop (𝓝 0) := by
  exact pointwise_tv D a w X ha hw (recurrence_limit D a w X hD ha hw hs hm ht hr) E

end

end CliqueSubdivisions.Arrival
