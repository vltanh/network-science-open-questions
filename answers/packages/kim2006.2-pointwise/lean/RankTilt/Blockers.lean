module

public import RankTilt.Loads

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {I V : Type} {m r D q : ℕ} {R : ℕ → Finset I}
  {H : V → Finset V} {Δ : Finset V → ℝ} {charge : Finset V → V → ℝ}

/-- A blocker contributes only when it lies outside the live set. -/
def blocker (R : ℕ → Finset I) (charge : Finset V → V → ℝ) (π : I ≃ V)
    (t : ℕ) (v : V) : ℝ :=
  if v ∈ sites R π t then 0 else charge (sites R π t) v / (t:ℝ)^2

def blockerWeight (m r : ℕ) (R : ℕ → Finset I) (charge : Finset V → V → ℝ)
    (π : I ≃ V) (v : V) : ℝ := ∑ t ∈ Ioc r m, blocker R charge π t v

variable [Fintype V]

theorem blocker_nonneg (h : interactionModel D H Δ charge) (R : ℕ → Finset I)
    (π : I ≃ V) (t : ℕ) (v : V) : 0 ≤ blocker R charge π t v := by
  unfold blocker
  split
  · exact le_rfl
  · exact div_nonneg ((h.2.1 _).2.2.2.1 v).1 (sq_nonneg _)

theorem blockerWeight_nonneg (h : interactionModel D H Δ charge) (R : ℕ → Finset I)
    (m r : ℕ) (π : I ≃ V) (v : V) : 0 ≤ blockerWeight m r R charge π v :=
  sum_nonneg fun t _ => blocker_nonneg h R π t v

theorem deficit_upper (h : interactionModel D H Δ charge) (S : Finset V) :
    Δ S ≤ 2 * (D:ℝ) * S.card := by
  have h₁ : (∑ e ∈ S, ((H e ∩ S.erase e).card:ℝ)) ≤ (S.card:ℝ) * D := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := S)
      (fun e _ => Nat.cast_le (α := ℝ) |>.mpr ((card_le_card inter_subset_left).trans
        (h.1 e) : (H e ∩ S.erase e).card ≤ D))
  linarith [(h.2.1 S).2.2.1]

theorem blockerWeight_total (hr : windows m R) (r : ℕ) (h : interactionModel D H Δ charge)
    (π : I ≃ V) : (∑ v, blockerWeight m r R charge π v) ≤
      2 * (D : ℝ) * harmonicTail m r := by
  unfold blockerWeight harmonicTail
  rw [sum_comm, mul_sum]
  refine sum_le_sum (fun t ht => ?_)
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp ht).1)
  let S := sites R π t
  have hsum : (∑ v, blocker R charge π t v) = (∑ e ∈ Sᶜ, charge S e) / (t:ℝ)^2 := by
    rw [div_eq_mul_inv, sum_mul]
    have he : Sᶜ = univ.filter (fun e => e ∉ S) := by ext; simp
    rw [he, sum_filter]
    refine sum_congr rfl (fun v _ => ?_)
    by_cases hv : v ∈ S
    · simp [blocker, show v ∈ sites R π t from hv, hv]
    · simp [blocker, show v ∉ sites R π t from hv, S, div_eq_mul_inv]
  have hbound := (h.2.1 S).2.2.2.2.trans (deficit_upper h S)
  rw [hsum]
  refine (div_le_div_of_nonneg_right hbound (sq_nonneg _)).trans_eq ?_
  rw [show S.card = t from sites_card hr π (mem_Ioc.mp ht).2]
  field_simp

variable [Fintype I]

/-- Ranks of sites with total blocking price greater than one. -/
def expensive (m r : ℕ) (R : ℕ → Finset I) (charge : Finset V → V → ℝ)
    (π : I ≃ V) : Finset I :=
  univ.filter (fun i => 1 < blockerWeight m r R charge π (π i))

/-- Upper-half ranks outside the assignment whose labels cost at most one. -/
def destinations (m r : ℕ) (R : ℕ → Finset I) (charge : Finset V → V → ℝ)
    (U : Finset I) (π : I ≃ V) : Finset I :=
  (R (m/2) ∪ U ∪ expensive m r R charge π)ᶜ

theorem expensive_card (hr : windows m R) (h : interactionModel D H Δ charge)
    (hs : sparse m r D) (π : I ≃ V) : 8 * (expensive m r R charge π).card ≤ m := by
  let A := expensive m r R charge π
  have hsum : (A.card : ℝ) ≤ 2 * D * harmonicTail m r := by
    calc
      _ = ∑ _ ∈ A, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ A, blockerWeight m r R charge π (π i) :=
        sum_le_sum (fun _ hi => (mem_filter.mp hi).2.le)
      _ ≤ ∑ i, blockerWeight m r R charge π (π i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => blockerWeight_nonneg h _ _ _ _ _)
      _ ≤ _ := by rw [Equiv.sum_comp π]; exact blockerWeight_total hr r h π
  have hb : 8 * (A.card : ℝ) ≤ m := by linarith [hs.2.1]
  exact_mod_cast hb

theorem destinations_card (hm : Fintype.card I = m) (hr : windows m R)
    (h : interactionModel D H Δ charge) (hs : sparse m r D)
    (U : Finset I) (hu : 8 * U.card ≤ m) (π : I ≃ V) :
    m ≤ 4 * (destinations m r R charge U π).card := by
  have hexp := expensive_card hr h hs π
  have hsize := hr.1 (m/2) (Nat.div_le_self _ _)
  have h₁ := card_union_le (R (m/2)) U
  have h₂ := card_union_le (R (m/2) ∪ U) (expensive m r R charge π)
  rw [destinations, card_compl, hm]
  omega

omit [Fintype V] in
theorem destination_spec {π : I ≃ V} {U : Finset I} {i : I}
    (hi : i ∈ destinations m r R charge U π) :
    i ∉ R (m/2) ∧ i ∉ U ∧ blockerWeight m r R charge π (π i) ≤ 1 := by
  simpa only [destinations, mem_compl, mem_union, not_or, expensive, mem_filter, mem_univ,
    true_and, not_lt, and_assoc] using hi

omit [Fintype V] in
theorem destinations_disjoint (m r : ℕ) (R : ℕ → Finset I) (charge : Finset V → V → ℝ)
    (U : Finset I) (π : I ≃ V) : Disjoint U (destinations m r R charge U π) :=
  disjoint_left.mpr (fun _ hu hd => (destination_spec hd).2.1 hu)

end RankTilt
