module

public import EdgeOrders.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

variable {V : Type} [LinearOrder V]
variable {G S T : Finset (V × V)} {e : V × V}

theorem simple.sub {G S : Finset (V × V)} (h : simple G) (hs : S ⊆ G) :
    simple S := fun i hi => h i (hs hi)

theorem degree_le_card (G : Finset (V × V)) (v : V) : degree G v ≤ G.card :=
  card_filter_le _ _

theorem degree_mono (h : S ⊆ T) (v : V) : degree S v ≤ degree T v :=
  card_le_card (filter_subset_filter _ h)

theorem degree_positive (he : e ∈ S) (v : V) (hv : e.1 = v ∨ e.2 = v) :
    0 < degree S v :=
  card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩⟩

theorem degree_erase (he : e ∈ S) (v : V) :
    degree (S.erase e) v + (if e.1 = v ∨ e.2 = v then 1 else 0) = degree S v := by
  unfold degree incident
  rw [card_filter, card_filter, sum_erase_add _ (fun i => if i.1 = v ∨ i.2 = v then (1 : ℕ) else 0) he]

theorem ways_nonneg (S : Finset (V × V)) (e : V × V) : 0 ≤ ways S e := by
  unfold ways
  positivity

theorem ways_at_least_one (he : e ∈ S) : 1 ≤ ways S e := by
  have hi : 1 ≤ (degree S e.1 : ℝ) := by
    exact_mod_cast degree_positive he _ (.inl rfl)
  have hj : 1 ≤ (degree S e.2 : ℝ) := by
    exact_mod_cast degree_positive he _ (.inr rfl)
  exact one_le_mul_of_one_le_of_one_le hi hj

theorem orderSum_empty {E : Type} [DecidableEq E] (w : Finset E → E → ℝ) :
    orderSum w ∅ = 1 := by simp [orderSum, peel]

theorem orderSum_step {E : Type} [DecidableEq E] (w : Finset E → E → ℝ)
    {S : Finset E} (hn : S.Nonempty) :
    orderSum w S = ∑ e ∈ S, w S e * orderSum w (S.erase e) := by
  let k := S.card - 1
  have hc : S.card = k + 1 := (Nat.sub_add_cancel (card_pos.mpr hn)).symm
  unfold orderSum
  rw [hc, peel]
  exact sum_congr rfl fun e he => by rw [card_erase_of_mem he]

variable [Fintype V]

omit [LinearOrder V] in
theorem degreeWeight_pos (j : V → ℕ) : 0 < degreeWeight j :=
  prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem pairings_pos (q : ℕ) : 0 < pairings q :=
  prod_pos fun i _ => by positivity

theorem degreeWeight_erase (hs : simple S) (he : e ∈ S) :
    degreeWeight (degree S) = ways S e * degreeWeight (degree (S.erase e)) := by
  have hn := (hs e he).ne
  have h (v : V) :
      (Nat.factorial (degree S v) : ℝ) =
        (if e.1 = v then (degree S e.1 : ℝ) else 1) *
        (if e.2 = v then (degree S e.2 : ℝ) else 1) *
          (Nat.factorial (degree (S.erase e) v) : ℝ) := by
    have hd := degree_erase he v
    by_cases h₁ : e.1 = v
    · subst v
      simp [hn.symm] at hd
      simp [hn.symm, ← hd, Nat.factorial_succ]
    by_cases h₂ : e.2 = v
    · subst v
      simp [hn] at hd
      simp [hn, ← hd, Nat.factorial_succ]
    simp [h₁, h₂] at hd
    simp [h₁, h₂, hd]
  unfold degreeWeight ways
  simp_rw [h]
  rw [prod_mul_distrib, prod_mul_distrib]
  simp

/-- Sum over incidences, counting each endpoint once. -/
theorem incidence_sum {A : Type} [AddCommMonoid A] (hg : simple G) (f : V → V × V → A) :
    (∑ v, ∑ e ∈ incident G v, f v e) = ∑ e ∈ G, (f e.1 e + f e.2 e) := by
  simp only [incident, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hn := (hg i hi).ne
  calc
    _ = ∑ v, ((if i.1 = v then f v i else 0) + if i.2 = v then f v i else 0) := by
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : i.1 = v
      · subst v
        simp [hn.symm]
      simp [hv]
    _ = _ := by simp [sum_add_distrib]

theorem degree_sum (hg : simple G) : (∑ v, degree G v) = 2 * G.card := by
  simpa [degree, two_mul, mul_two] using incidence_sum hg (fun _ _ => (1 : ℕ))

theorem degree_sum_real (hg : simple G) :
    (∑ v, (degree G v : ℝ)) = 2 * (G.card : ℝ) := by
  exact_mod_cast degree_sum hg

theorem eligible_mem (F : Finset (V × V)) (i : V × V) :
    i ∈ eligible F ↔ i.1 < i.2 ∧ i ∉ F := by simp [eligible]

theorem eligible_subset (hg : simple G) (hs : S ⊆ G) : S ⊆ eligible (G \ S) := by
  intro i hi
  exact (eligible_mem _ _).mpr ⟨hg _ (hs hi), fun h => (mem_sdiff.mp h).2 hi⟩

/-- Each residual edge admits at least one point pair in equation (2.1). -/
theorem remainingLower (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    (S.card : ℝ) ≤ available G S := by
  calc
    _ = ∑ _ ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ S, ways S i := sum_le_sum fun _ hi => ways_at_least_one hi
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (eligible_subset hg hs)
      (fun i _ _ => ways_nonneg _ i)

theorem available_pos (hg : simple G) (hs : S ⊆ G) (hn : S.Nonempty) :
    0 < available G S :=
  (Nat.cast_pos.mpr (card_pos.mpr hn)).trans_le (remainingLower G S hg hs)

private theorem distinct_sum (S : Finset (V × V)) :
    2 * (∑ i ∈ eligible (∅ : Finset (V × V)), ways S i) +
      ∑ v, (degree S v : ℝ)^2 = (∑ v, (degree S v : ℝ))^2 := by
  let w (e : V × V) := if e.1 < e.2 then ways S e else 0
  have h (e : V × V) :
      w e + w (e.2,e.1) + (if e.1 = e.2 then (degree S e.1 : ℝ)^2 else 0) = ways S e := by
    obtain ⟨i,j⟩ := e
    rcases lt_trichotomy i j with h|rfl|h
    · simp [w, h, h.ne, h.not_gt]
    · simp [w, ways, sq]
    · simp [w, h, h.ne', h.not_gt, ways, mul_comm]
  have hsum := congrArg (fun f : V × V → ℝ => ∑ e, f e) (funext h)
  have hs : (∑ e : V × V, w (e.2,e.1)) = ∑ e, w e :=
    Equiv.sum_comp (Equiv.prodComm V V) w
  have hdiag : (∑ e : V × V, if e.1 = e.2 then (degree S e.1 : ℝ)^2 else 0) =
      ∑ v, (degree S v : ℝ)^2 := by simp [Fintype.sum_prod_type]
  have hall : (∑ e, ways S e) = (∑ v, (degree S v : ℝ))^2 := by
    simp [Fintype.sum_prod_type, ways, sq, sum_mul, mul_sum]
    rw [sum_comm]
  simp only [sum_add_distrib, hs, hdiag, hall] at hsum
  simpa [eligible, sum_filter, two_mul, w] using hsum

/-- Split the point pairs into eligible, loop and previously joined vertex pairs. -/
theorem pairPartition (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    available G S + blocked G S = pairCount S.card := by
  have hf : G \ S ⊆ eligible (∅ : Finset (V × V)) := by
    intro i hi
    exact (eligible_mem _ _).mpr ⟨hg _ (mem_sdiff.mp hi).1, notMem_empty _⟩
  have hsplit : eligible (G \ S) = eligible (∅ : Finset (V × V)) \ (G \ S) := by
    ext i
    simp only [eligible_mem, mem_sdiff, notMem_empty, not_false_eq_true, and_true]
  have h₁ := sum_sdiff (f := ways S) hf
  have h₂ := distinct_sum S
  rw [degree_sum_real (hg.sub hs)] at h₂
  have h₃ : (∑ v, (degree S v : ℝ) * ((degree S v : ℝ) - 1) / 2) =
      ((∑ v, (degree S v : ℝ)^2) - 2 * (S.card : ℝ)) / 2 := by
    simp only [mul_sub, mul_one, ← sq, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, degree_sum_real (hg.sub hs)]
  unfold available blocked pairCount
  rw [hsplit, h₃]
  linarith

end EdgeOrders
