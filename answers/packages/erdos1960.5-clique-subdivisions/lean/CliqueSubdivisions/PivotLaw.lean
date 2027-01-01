module

public import CliqueSubdivisions.PivotKernel

/-! Condition on the entire labelled kernel. Every branch stub gets the same
total number of approaching slots across shuffles. Slots in components of
degree two have no branch terminal and only decrease the upper bound. -/

@[expose] public section

namespace CliqueSubdivisions.Pivot

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {V : Type} [DecidableEq V] {m : ℕ} {v : Slot m → V}
    {q : Slot m → Slot m} {i j : Slot m}

def group (v : Slot m → V) (q : Slot m → Slot m) :=
  univ.filter fun π : Shuffle m => kernel v π = q

@[simp] lemma group_iff {π : Shuffle m} : π ∈ group v q ↔ kernel v π = q := by simp [group]

/-- Number of starts reaching j, summed over all shuffles with prescribed kernel q. -/
def load (v : Slot m → V) (q : Slot m → Slot m) (j : Slot m) :=
  ∑ π ∈ group v q, (univ.filter fun i => compressed v π i = j).card

lemma load_le (hq : (group v q).Nonempty) (hi : i ∈ branches v) (hj : j ∈ branches v) :
    load v q i ≤ load v q j := by
  obtain ⟨π,hπ⟩ := hq
  obtain rfl := (group_iff.mp hπ).symm
  obtain ⟨σ,he,hσ,hc⟩ := exchange (kernel_back v π) (fun _ => kernel_inside π)
    (fun _ => kernel_ne π) hi hj
  refine sum_le_sum_of_injOn (Equiv.mulRight (σ⁻¹)) (Equiv.mulRight (σ⁻¹)).injective.injOn
    ?_ ?_ (fun _ _ _ => Nat.zero_le _)
  · intro ψ hψ
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hψ
    exact group_iff.mpr ((kernel_preserve hσ hc φ).mpr (group_iff.mp hφ))
  intro φ _
  rw [← he]
  exact load_map hσ φ hi

lemma load_bound (hq : (group v q).Nonempty) (hi : i ∈ branches v) :
    (branches v).card * load v q i ≤ (group v q).card * Fintype.card (Slot m) := by
  calc
    _ = ∑ _j ∈ branches v, load v q i := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ j ∈ branches v, load v q j := sum_le_sum fun _ hj => load_le hq hi hj
    _ = ∑ π ∈ group v q, (univ.filter fun i => compressed v π i ∈ branches v).card := by
      rw [load_sum]
    _ ≤ ∑ _π ∈ group v q, Fintype.card (Slot m) := sum_le_sum fun _ _ => card_le_univ _
    _ = _ := by rw [sum_const,smul_eq_mul]
where
  load_sum : (∑ j ∈ branches v, load v q j) =
      ∑ π ∈ group v q, (univ.filter fun i => compressed v π i ∈ branches v).card := by
    unfold load
    rw [sum_comm]
    exact sum_congr rfl fun π _ => sum_card_fiberwise_eq_card_filter _ _ _

/-- Starting slots whose first branch terminal belongs to U. -/
def hits (v : Slot m → V) (π : Shuffle m) (U : Finset (Slot m)) :=
  univ.filter fun i => compressed v π i ∈ U

/-- A first moment bound at fixed labelled branch pairing. -/
lemma conditional (hq : (group v q).Nonempty) {U : Finset (Slot m)} (hU : U ⊆ branches v) :
    (branches v).card * (∑ π ∈ group v q, (hits v π U).card) ≤
      U.card * ((group v q).card * Fintype.card (Slot m)) := by
  have he : (∑ π ∈ group v q, (hits v π U).card) = ∑ j ∈ U, load v q j := by
    unfold load hits
    rw [sum_comm (s := U)]
    exact sum_congr rfl fun π _ => (sum_card_fiberwise_eq_card_filter _ _ _).symm
  rw [he,mul_sum]
  refine (sum_le_sum fun j hj => load_bound hq (hU hj)).trans_eq ?_
  rw [sum_const,smul_eq_mul]

lemma conditional_real (hq : (group v q).Nonempty) {U : Finset (Slot m)}
    (hU : U ⊆ branches v) {K : ℕ} (hk : U.card ≤ K) {L : ℝ}
    (hb : 0 < (branches v).card) (hL : slots m ≤ L*(branches v).card) :
    (∑ π ∈ group v q, ((hits v π U).card:ℝ)) ≤ (group v q).card * (K * L) := by
  have hb' : 0 < ((branches v).card:ℝ) := by exact_mod_cast hb
  apply le_of_mul_le_mul_left _ hb'
  rw [← Nat.cast_sum]
  have h := (conditional hq hU).trans (Nat.mul_le_mul_right _ hk)
  calc
    _ ≤ (K:ℝ) * ((group v q).card * slots m) := by unfold slots; exact_mod_cast h
    _ ≤ K * ((group v q).card * (L*(branches v).card)) := by gcongr
    _ = _ := by ring

lemma group_average {E : (Slot m → Slot m) → Prop} {K : ℕ} {L : ℝ}
    (hb : 0 < (branches v).card) (hL : slots m ≤ L*(branches v).card)
    (w : Shuffle m → ℝ) (he : ∀ π, ¬ E (kernel v π) → w π = 0)
    (hw : ∀ q, (group v q).Nonempty → ∃ U ⊆ branches v, U.card ≤ K ∧
      ∀ π ∈ group v q, w π ≤ (hits v π U).card) :
    ∑ π, w π ≤ mass univ (fun π => E (kernel v π)) * (K*L) := by
  have hm : mass univ (fun π => E (kernel v π)) * (K*L) =
      ∑ π, if E (kernel v π) then K*L else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mass]
  rw [hm,← sum_fiberwise univ (kernel v) w,← sum_fiberwise univ (kernel v)
    (fun π => if E (kernel v π) then (K:ℝ)*L else 0)]
  apply sum_le_sum
  intro q _
  change ∑ π ∈ group v q, w π ≤ ∑ π ∈ group v q, if E (kernel v π) then (K:ℝ)*L else 0
  by_cases hg : (group v q).Nonempty
  · by_cases hh : E q
    · obtain ⟨U,hU,hK,hB⟩ := hw q hg
      refine (sum_le_sum hB).trans ((conditional_real hg hU hK hb hL).trans_eq ?_)
      rw [sum_congr rfl (g := fun _ => (K:ℝ)*L) (fun π hπ =>
        ite_eq_left (show E (kernel v π) by rw [group_iff.mp hπ];exact hh)),
        sum_const,nsmul_eq_mul]
    exact sum_le_sum fun π hπ => by
      have hn : ¬ E (kernel v π) := by rw [group_iff.mp hπ]; exact hh
      rw [he π hn,ite_eq_right hn]
  rw [not_nonempty_iff_eq_empty.mp hg,sum_empty,sum_empty]

lemma same_branch (hi : i ∈ branches v) (he : v j = v i) : j ∈ branches v :=
  mem_filter.mpr ⟨mem_univ _,by rw [he]; exact (mem_filter.mp hi).2⟩

variable {α : Type} {r : α → Slot m} {p : Slot m → Slot m}

lemma traces {L : V → Option α} {a : α} (hr : ∀ a, r a ∈ branches v)
    (hp : ∀ i ∈ branches v, p i ∈ branches v) (he : ∀ i ∈ branches v, p i = q i)
    (h : Trace v r p L a i) : i ∈ branches v ∧ Trace v r q L a i := by
  induction h with
  | start => exact ⟨hr _,.start⟩
  | @next i j _ hl hj ih =>
    refine ⟨same_branch (hp i ih.1) hj,.next ih.2 ?_ ?_⟩
    · rw [← he _ ih.1]; exact hl
    rw [← he _ ih.1]; exact hj

lemma routed (hr : ∀ a, r a ∈ branches v)
    (hp : ∀ i ∈ branches v, p i ∈ branches v) (he : ∀ i ∈ branches v, p i = q i)
    (h : Routed v r p) : Routed v r q := by
  obtain ⟨L,hL,hh⟩ := h
  refine ⟨L,hL,fun a b hab => ?_⟩
  obtain ⟨i,hi,hj⟩ := hh a b hab
  obtain ⟨hm,hf⟩ := traces hr hp he hi
  exact ⟨i,hf,by rw [← he _ hm];exact (traces hr hp he hj).2⟩

lemma route_kernel (hr : ∀ a, r a ∈ branches v) (π : Shuffle m) :
    Routed v r (kernel v π) ↔ Routed v r (compressed v π) :=
  ⟨routed hr (fun _ => kernel_inside π) (fun _ => kernel_eq π),
    routed hr ((law_branches v).inside π (mem_univ _)) (fun _ hi => (kernel_eq π hi).symm)⟩

/-- The arm search bound weighted by the number of slots reaching a marked set. -/
lemma weighted_search [Fintype α] {D k K : ℕ} {L : ℝ}
    (hk : 65536*(D+1)^4 ≤ k) (hb : k^7 ≤ (branches v).card)
    (ha : Fintype.card α ≤ (D+1)^2) (hf : Branches D v r (branches v))
    (hL : slots m ≤ L*(branches v).card)
    (w : Shuffle m → ℝ) (he : ∀ π, Routed v r (compressed v π) → w π = 0)
    (hw : ∀ q, (group v q).Nonempty → ∃ U ⊆ branches v, U.card ≤ K ∧
      ∀ π ∈ group v q, w π ≤ (hits v π U).card) :
    ∑ π, w π ≤ Fintype.card (Shuffle m) * (risk D k * (K*L)) := by
  have hk' := k_pos hk
  have hb' : 0 < (branches v).card := (show 0 < k^7 by positivity).trans_le hb
  refine (group_average (E := fun q => ¬ Routed v r q) hb' hL w
    (fun π hh => he π ((route_kernel hf.here π).mp (not_not.mp hh))) hw).trans ?_
  have hr := search hk hb ha (law_branches v) hf
  simp only [route_kernel hf.here,card_univ] at hr ⊢
  rw [← mul_assoc _ (risk D k)]
  have hl : 0 ≤ L := nonneg_of_mul_nonneg_left
    (le_trans (show 0 ≤ slots m by unfold slots; positivity) hL)
    (by exact_mod_cast hb')
  exact mul_le_mul_of_nonneg_right hr (by positivity)

end

end CliqueSubdivisions.Pivot
