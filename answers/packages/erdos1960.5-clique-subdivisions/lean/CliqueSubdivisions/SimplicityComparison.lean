module

public import CliqueSubdivisions.SimplicityWords
public import CliqueSubdivisions.Histogram

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {s u m : ℕ}

def histogram (x : ListX s u) (i : ℕ) :=
  (univ.filter fun j => (x j).val = i+2).card

def number (m : ℕ) (x : ListX s u) := if total x = u then simpleCount m x else 0

def simpleTotal (s m u : ℕ) := ∑ x : ListX s u, number m x

def simplePart (s m u : ℕ) (y : ℕ → ℕ) :=
  ∑ x : ListX s u, if histogram x = y then number m x else 0

def simpleLaw (s m u : ℕ) (y : ℕ → ℕ) := simplePart s m u y / simpleTotal s m u

lemma simplePart_sum (s m u : ℕ) : HasSum (simplePart s m u) (simpleTotal s m u) := by
  unfold simplePart simpleTotal
  exact hasSum_sum fun x _ => hasSum_ite_eq' (histogram x) (number m x)

lemma simpleLaw_sum (hz : 0 < simpleTotal s m u) : HasSum (simpleLaw s m u) 1 := by
  have h := (simplePart_sum s m u).div_const (simpleTotal s m u)
  rw [div_self hz.ne'] at h
  exact h

lemma simple_nonneg (hz : 0 < simpleTotal s m u) (y : ℕ → ℕ) : 0 ≤ simpleLaw s m u y := by
  apply div_nonneg _ hz.le
  apply sum_nonneg
  intro x _
  unfold number
  split
  · split
    · exact sum_nonneg fun _ _ => bit_nonneg _
    exact le_rfl
  exact le_rfl

private lemma cap_pos (hs : 32 ≤ s) (h : s ≤ m) : 0 < factor s m * baseline h :=
  mul_pos (factor_pos _ _) (lt_of_lt_of_le (by norm_num) (baseline_pos h hs))

private lemma pointwise (hm : 2*m = 2*s+u) (h : s ≤ m) (x : ListX s u) :
    number m x ≤ factor s m * baseline h * term u x := by
  by_cases he : total x = u
  · obtain ⟨w,hw,hsub⟩ := allocate x he hm h
    rw [number,term,ite_eq_left he,ite_eq_left he,simple_count hw,mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (accept_anti hsub) (factor_pos _ _).le) (product_pos _).le
  simp [number,term,he]

private lemma raw_form (s u : ℕ) (y : ℕ → ℕ) :
    completeMass s u u y =
      (∑ x : ListX s u, if histogram x = y then term u x else 0) / weight s u u := by
  unfold completeMass
  apply congrArg (· / _)
  apply sum_congr rfl
  intro x _
  change (if total x = u ∧ histogram x = y then product x else 0) = _
  by_cases h : total x = u <;> simp [term,h]

private lemma common_part (hs : 32 ≤ s) (hu : 2*u ≤ s) (hm : 2*m = 2*s+u)
    (h : s ≤ m) (hz : 0 < simpleTotal s m u) (y : ℕ → ℕ) :
    (simpleTotal s m u / (factor s m * baseline h * weight s u u)) *
      simpleLaw s m u y ≤ completeMass s u u y := by
  have hf := cap_pos hs h
  have hw : 0 < weight s u u := Histogram.weight_pos _ (by omega)
  rw [simpleLaw,raw_form, div_mul_div_comm, mul_comm (simpleTotal _ _ _),
    mul_div_mul_right _ _ hz.ne']
  rw [← div_div, div_le_div_iff_of_pos_right hw, div_le_iff₀ hf, mul_comm, mul_sum]
  apply sum_le_sum
  intro x _
  by_cases he : histogram x = y
  · rw [ite_eq_left he, ite_eq_left he]
    exact pointwise hm h x
  simp [he]

private lemma pointwise_loss (hs : 32 ≤ s) (hm : 2*m = 2*s+u) (h : s ≤ m)
    (x : ListX s u) :
    factor s m * baseline h * term u x - number m x ≤
      (factor s m * 10 / slots m) * (term u x * cost x) := by
  by_cases he : total x = u
  · obtain ⟨w,hw,hsub⟩ := allocate x he hm h
    rw [number,term,ite_eq_left he,ite_eq_left he,simple_count hw]
    have hn := mul_le_mul_of_nonneg_left (allocated_loss hw hsub hs)
      (mul_nonneg (factor_pos s m).le (product_pos x).le)
    convert hn using 1 <;> ring
  simp [number,term,he]

private lemma normalized_loss (hs : 32 ≤ s) (hu : 2*u ≤ s) (hm : 2*m = 2*s+u)
    (h : s ≤ m) :
    1 - simpleTotal s m u / (factor s m * baseline h * weight s u u) ≤
      4096*(u:ℝ)/s := by
  have hf := cap_pos hs h
  have hw : 0 < weight s u u := Histogram.weight_pos _ (by omega)
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : (s:ℝ) ≤ slots m := by
    rw [slots_eq]
    exact_mod_cast (show s ≤ 2*m by omega)
  have hn' : 0 < slots m := hs'.trans_le hn
  have hf' := factor_pos s m
  have h₁ := sum_le_sum (s := univ) fun x _ => pointwise_loss hs hm h x
  rw [sum_sub_distrib, ← mul_sum, sum_term, ← mul_sum] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (weighted_cost hu) (by positivity))
  let H := factor s m * baseline h * weight s u u
  have hH : 0 < H := mul_pos hf hw
  rw [show 1 - simpleTotal s m u / H = (H - simpleTotal s m u) / H by
    rw [sub_div, div_self hH.ne'], div_le_iff₀ hH]
  refine h₂.trans ?_
  have hb : 180 / slots m ≤ 4096 * baseline h / s := by
    rw [div_le_div_iff₀ hn' hs']
    have hv : 180 ≤ 4096 * baseline h := by linarith only [baseline_pos h hs]
    exact mul_le_mul hv hn hs'.le (by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ factor s m * weight s u u * u by positivity)
  unfold H
  convert h₃ using 1 <;> ring

lemma variation_unit {X : Type} {p q : X → ℝ} (hp : HasSum p 1) (hq : HasSum q 1)
    (hp₀ : ∀ y, 0 ≤ p y) (hq₀ : ∀ y, 0 ≤ q y) : variation p q ≤ 1 := by
  refine Histogram.variation_loss hq hp hp₀ 0 hq (fun y => ?_)
  simp [hq₀ y]

/-- Conditioning the shuffled degree assignment on simplicity costs O(u/s). -/
lemma comparison (hs : 32 ≤ s) (hu : 2*u ≤ s) (hm : 2*m = 2*s+u)
    (hz : 0 < simpleTotal s m u) :
    variation (simpleLaw s m u) (completeMass s u u) ≤ simplicityCost s u := by
  have h : s ≤ m := by omega
  let c := simpleTotal s m u / (factor s m * baseline h * weight s u u)
  have hp := Histogram.complete_sum u (show u ≤ s by omega)
  have hq := simpleLaw_sum hz
  rw [simplicityCost, ite_eq_left ⟨hs,hu⟩]
  refine le_min (variation_unit hq hp (simple_nonneg hz)
    (Histogram.complete_nonneg _ (by omega))) ?_
  refine le_trans ?_ (normalized_loss hs hu hm h)
  have hh := hp.sub (hq.mul_left c)
  rw [mul_one] at hh
  exact Histogram.variation_loss hp hq (simple_nonneg hz) c hh
    (fun y => ⟨common_part hs hu hm h hz y, le_rfl⟩)

end

end CliqueSubdivisions.Simplicity
