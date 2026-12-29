module

public import SparseColours.Selection
public import SparseColours.Occupation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

lemma ends (e : Pair V) : e.val.1 ≠ e.val.2 := (mem_offDiag.mp e.property).2.2

lemma incident_iff (u : V) (e : Pair V) :
    incident u e = true ↔ u = e.val.1 ∨ u = e.val.2 := by simp [incident]

lemma incident_rate (hn : 2 ≤ Fintype.card V) (u : V) :
    rate (incident u) = 2 / Fintype.card V := pair_hit_vertex hn u

lemma incident_prob (e : Pair V) :
    avg (fun v => flag (incident v) e) = 2 / Fintype.card V := pair_hit_edge e

lemma root_nonempty (hn : 2 ≤ Fintype.card V) (u : V) : Nonempty (Selected (incident u)) := by
  by_contra h
  have hh : IsEmpty (Selected (incident u)) := not_nonempty_iff.mp h
  have h₀ := selected_card (incident u)
  have hpos : 0 < (Fintype.card V:ℝ) := by exact_mod_cast show 0 < Fintype.card V by omega
  rw [incident_rate hn] at h₀
  simp only [Fintype.card_eq_zero,Nat.cast_zero,mul_zero] at h₀
  exact (div_pos (by norm_num : (2:ℝ)>0) hpos).ne h₀

lemma pair_total (f : V → V → ℝ) :
    (∑ e : Pair V, f e.val.1 e.val.2) = ∑ a, ∑ b, if a ≠ b then f a b else 0 := by
  have h : (univ : Finset V).offDiag =
      (univ : Finset (V × V)).filter (fun e => e.1 ≠ e.2) := by
    ext e
    simp [mem_offDiag]
  rw [pair_sum (fun x => f x.1 x.2),h,sum_filter,Fintype.sum_prod_type]

lemma pair_total_diag (f : V → V → ℝ) :
    ∑ a, ∑ b, f a b = (∑ e : Pair V, f e.val.1 e.val.2) + ∑ a, f a a := by
  rw [pair_total,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  calc
    _ = ∑ b, ((if a ≠ b then f a b else 0) + if a = b then f a b else 0) := by
      apply sum_congr rfl
      intro b _
      by_cases h : a = b <;> simp [h]
    _ = _ := by simp [sum_add_distrib]

lemma other_total (u : V) (f : V → ℝ) :
    (∑ e : Pair V, flag (incident u) e * f (other u e)) =
      2 * ∑ i, if u ≠ i then f i else 0 := by
  let g (i : V) := if u ≠ i then f i else 0
  have gz : g u = 0 := by simp [g]
  have he (e : Pair V) : flag (incident u) e * f (other u e) =
      (if u = e.val.1 then g e.val.2 else 0) + if u = e.val.2 then g e.val.1 else 0 := by
    have := ends e
    simp only [flag,incident_iff,other,g]
    split_ifs <;> grind
  simp only [he,sum_add_distrib]
  have h (a b : V) : (if a ≠ b then if u = a then g b else 0 else 0) =
      if u = a then g b else 0 := by
    by_cases ha : u = a
    · subst a
      by_cases hb : u = b
      · subst b; simp [gz]
      · simp [hb]
    · simp [ha]
  have h' (a b : V) : (if a ≠ b then if u = b then g a else 0 else 0) =
      if u = b then g a else 0 := by
    by_cases hab : a = b
    · subst b; exact h a a
    · simp [hab]
  rw [pair_total (fun a b => if u = a then g b else 0),
    pair_total (fun a b => if u = b then g a else 0)]
  simp only [h,h',sum_ite_irrel,Fintype.sum_ite_eq,sum_const_zero]
  simp [g,two_mul]

lemma other_avg (u : V) (f : V → ℝ) :
    avg (fun e => flag (incident u) e * f (other u e)) =
      (2 / Fintype.card V) * ((∑ i, if u ≠ i then f i else 0) / (Fintype.card V - 1 : ℝ)) := by
  rw [avg,other_total,pair_normalise]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma selected_other (hn : 2 ≤ Fintype.card V) (u : V) (f : V → ℝ) :
    avg (fun e : Selected (incident u) => f (other u e.val)) =
      (∑ i, if u ≠ i then f i else 0) / (Fintype.card V - 1 : ℝ) := by
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast show 0 < Fintype.card V by omega
  apply mul_left_cancel₀ (show (2 / Fintype.card V:ℝ) ≠ 0 from (div_pos (by norm_num) hn').ne')
  rw [← other_avg,select_avg,incident_rate hn]

def meets (U : Finset V) (e : Pair V) : Bool := decide (e.val.1 ∈ U ∨ e.val.2 ∈ U)

lemma meets_rate (hn : 2 ≤ Fintype.card V) (U : Finset V) :
    rate (meets U) ≤ U.card * (2 / (Fintype.card V:ℝ)) := by
  have ht (e : Pair V) : flag (meets U) e ≤ ∑ v ∈ U, flag (incident v) e := by
    by_cases he : meets U e = true
    · obtain ⟨v,hv,hi⟩ : ∃ v ∈ U, incident v e = true := by
        have h := of_decide_eq_true he
        rcases h with h | h
        · exact ⟨_,h,by simp [incident]⟩
        · exact ⟨_,h,by simp [incident]⟩
      refine le_trans ?_ (single_le_sum (fun i _ => flag_nn (incident i) e) hv)
      simp [flag,hi,he]
    · exact le_trans (by simp [flag,he] : flag (meets U) e ≤ 0)
        (sum_nonneg (fun _ _ => flag_nn _ _))
  refine (avg_le ht).trans_eq ?_
  rw [avg_sum]
  change ∑ v ∈ U, rate (incident v) = _
  simp [incident_rate hn]

lemma degree_miss {x : Graph V} {u : V} (h : degree (incident u) x = 0) :
    ∀ e ∈ x, incident u e ≠ true := by
  intro e he hi
  have h₁ : e ∈ removed (incident u) x := Multiset.mem_filter.mpr ⟨he,hi⟩
  rw [Multiset.card_eq_zero.mp h] at h₁
  exact Multiset.notMem_zero _ h₁

lemma can_choose (u : V) (e : Pair V) (he : incident u e = true) :
    (u = e.val.1 ∧ other u e = e.val.2) ∨ (u = e.val.2 ∧ other u e = e.val.1) := by
  have h := (incident_iff u e).mp he
  have := ends e
  unfold other
  split <;> grind

end SparseColours.Occ
