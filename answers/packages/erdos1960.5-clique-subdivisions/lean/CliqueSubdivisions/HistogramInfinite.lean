module

public import CliqueSubdivisions.HistogramProduct

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace Histogram

variable {R : ℕ} {a : ℕ → ℝ}

def BoundedBy (R : ℕ) (y : ℕ → ℕ) := ∀ i ≥ R, y i = 0

def truncate (R : ℕ) (y : ℕ → ℕ) (i : Fin R) := y i.val

def pad (x : Fin R → ℕ) (i : ℕ) := if h : i < R then x ⟨i,h⟩ else 0

def extendMass (p : (Fin R → ℕ) → ℝ) (y : ℕ → ℕ) :=
  if BoundedBy R y then p (truncate R y) else 0

lemma pad_bounded (x : Fin R → ℕ) : BoundedBy R (pad x) := by
  intro i hi
  rw [pad, dite_eq_right (not_lt.mpr hi)]

lemma truncate_pad (x : Fin R → ℕ) : truncate R (pad x) = x := by
  funext i
  simp [truncate, pad, i.isLt]

lemma bounded_pad {y : ℕ → ℕ} (h : BoundedBy R y) : pad (truncate R y) = y := by
  funext i
  rw [pad]
  split
  · rfl
  · rename_i hi; exact (h _ (not_lt.mp hi)).symm

lemma pad_injective (R : ℕ) : Function.Injective (pad (R := R)) :=
  Function.LeftInverse.injective (g := truncate R) truncate_pad

lemma extend_sum_mass {p : (Fin R → ℕ) → ℝ} {v : ℝ} (hs : HasSum p v) :
    HasSum (extendMass p) v := by
  apply ((pad_injective R).hasSum_iff (fun y hy => ?_)).mp
  · apply hs.congr_fun
    intro x
    rw [Function.comp_apply, extendMass, ite_eq_left (pad_bounded x), truncate_pad]
  exact ite_eq_right (fun h => hy ⟨truncate R y, bounded_pad h⟩)

lemma variation_extend {p q : (Fin R → ℕ) → ℝ} (hp : Summable p) (hq : Summable q) :
    variation (extendMass p) (extendMass q) = variation p q := by
  have h : HasSum (fun y => |extendMass p y - extendMass q y|) (∑' y, |p y - q y|) := by
    apply (extend_sum_mass (hp.sub hq).abs.hasSum).congr_fun
    intro y
    by_cases hy : BoundedBy R y <;> simp [extendMass, hy]
  rw [variation, variation, h.tsum_eq]

private lemma support_limit {f : (ℕ → ℕ) → ℝ} {v : ℕ → ℝ} {c : ℝ}
    (hn : ∀ y, 0 ≤ f y) (hf : ∀ y, f y ≠ 0 → ∃ R, BoundedBy R y)
    (hs : ∀ᶠ R in atTop, HasSum (f ∘ (pad (R := R))) (v R)) (hv : Tendsto v atTop (𝓝 c)) :
    HasSum f c := by
  let g (R : ℕ) (y : ℕ → ℕ) := if BoundedBy R y then f y else 0
  have hg : ∀ᶠ R in atTop, HasSum (g R) (v R) := by
    filter_upwards [hs] with R hR
    apply (extend_sum_mass hR).congr_fun
    intro y
    by_cases hy : BoundedBy R y
    · simp only [g, extendMass, hy, ite_true, Function.comp_apply, bounded_pad hy]
    simp [g, extendMass, hy]
  have hp (y : ℕ → ℕ) : ∀ᶠ R in atTop, g R y = f y := by
    by_cases hy : f y = 0
    · exact Eventually.of_forall fun _ => by simp [g, hy]
    obtain ⟨K,hK⟩ := hf y hy
    filter_upwards [eventually_ge_atTop K] with R hR
    exact ite_eq_left (show BoundedBy R y from fun i hi => hK i (hR.trans hi))
  have hb (s : Finset (ℕ → ℕ)) : ∑ y ∈ s, f y ≤ c := by
    apply ge_of_tendsto hv
    filter_upwards [hg, s.eventually_all.mpr (fun y _ => hp y)] with R hR hEq
    rw [← sum_congr rfl hEq]
    exact (hR.summable.sum_le_tsum s (fun y _ => by
      unfold g
      split
      · exact hn y
      exact le_rfl)).trans_eq hR.tsum_eq
  have hx := summable_of_sum_le hn hb
  have he : ∑' y, f y = c := by
    refine le_antisymm (hx.tsum_le_of_sum_le hb) (le_of_tendsto hv ?_)
    filter_upwards [hg] with R hR
    apply hasSum_le _ hR hx.hasSum
    intro y
    unfold g
    split
    · exact le_rfl
    exact hn y
  rw [← he]
  exact hx.hasSum

lemma sequence_nonneg (ha : ∀ i, 0 ≤ a i) (y : ℕ → ℕ) : 0 ≤ poissonSequence a y := by
  unfold poissonSequence
  split
  · refine mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => ?_)
    exact div_nonneg (pow_nonneg (ha i) _) (Nat.cast_nonneg _)
  exact le_rfl

private lemma sequence_support (a : ℕ → ℝ) (y : ℕ → ℕ) (h : poissonSequence a y ≠ 0) :
    ∃ R, BoundedBy R y := by
  by_contra hn
  exact h (dite_eq_right hn)

def cutoffFactor (a : ℕ → ℝ) (R : ℕ) := Real.exp ((∑ i ∈ range R, a i) - ∑' i, a i)

lemma cutoff_tendsto (hs : Summable a) : Tendsto (cutoffFactor a) atTop (𝓝 1) := by
  have h := (hs.hasSum.tendsto_sum_nat.sub_const (∑' i, a i)).rexp
  rw [sub_self, Real.exp_zero] at h
  exact h

lemma sequence_pad (a : ℕ → ℝ) (x : Fin R → ℕ) :
    poissonSequence a (pad x) = cutoffFactor a R * poissonVector (fun i : Fin R => a i.val) x := by
  have h : ∃ K, ∀ i ≥ K, pad x i = 0 := ⟨R, pad_bounded x⟩
  have hsub : Nat.find h ≤ R := Nat.find_min' h (pad_bounded x)
  have hp : (∏ i ∈ range (Nat.find h), a i ^ pad x i / (pad x i).factorial) =
      ∏ i ∈ range R, a i ^ pad x i / (pad x i).factorial := by
    apply prod_subset (range_mono hsub)
    intro i _ hi
    have hi' := Nat.find_spec h i (not_lt.mp (mt mem_range.mpr hi))
    simp [hi']
  rw [poissonSequence, dite_eq_left h, hp, prod_range, poissonVector]
  have he : ∀ i : Fin R, pad x i.val = x i := fun i => congrFun (truncate_pad x) i
  simp only [he, poissonAtom, mul_div_assoc, prod_mul_distrib, ← Real.exp_sum,
    sum_neg_distrib, Fin.sum_univ_eq_sum_range]
  rw [cutoffFactor, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma sequence_sum (ha : ∀ i, 0 ≤ a i) (hs : Summable a) : HasSum (poissonSequence a) 1 := by
  refine support_limit (sequence_nonneg ha) (sequence_support a) ?_ (cutoff_tendsto hs)
  refine Eventually.of_forall fun R => ?_
  have h := (vector_sum (fun i : Fin R => a i.val)).mul_left (cutoffFactor a R)
  rw [mul_one] at h
  exact h.congr_fun (sequence_pad a)

private lemma prefix_append {K : ℕ} (y : Fin R → ℕ) (z : Fin K → ℕ) :
    truncate R (pad ((Fin.appendEquiv R K) (y,z))) = y := by
  funext i
  have ht := congrFun (truncate_pad ((Fin.appendEquiv R K) (y,z))) (i.castAdd K)
  rw [Fin.appendEquiv_apply, Fin.append_left] at ht
  exact ht

private lemma append_product {K : ℕ} (a : ℕ → ℝ) (y : Fin R → ℕ) (z : Fin K → ℕ) :
    poissonVector (fun i => a i.val) ((Fin.appendEquiv R K) (y,z)) =
    poissonVector (fun i => a i.val) y * poissonVector (fun i => a (R+i.val)) z := by
  rw [poissonVector, Fin.prod_univ_add (a := R) (b := K)]
  simp only [poissonVector, Fin.appendEquiv_apply, Fin.val_castAdd,
    Fin.val_natAdd, Fin.append_left, Fin.append_right]

private lemma prefix_vector (a : ℕ → ℝ) (R K : ℕ) (x : Fin R → ℕ) :
    HasSum (fun y : Fin (R+K) → ℕ => if truncate R (pad y) = x then
        poissonVector (fun i => a i.val) y else 0)
      (poissonVector (fun i => a i.val) x) := by
  have hq := vector_sum (fun i : Fin K => a (R+i.val))
  rw [← (Fin.appendEquiv R K).hasSum_iff]
  let p (y : Fin R → ℕ) := if y = x then poissonVector (fun i => a i.val) x else 0
  have hp : HasSum p (poissonVector (fun i => a i.val) x) := by
    have h := hasSum_single (f := p) x (fun y hy => ite_eq_right hy)
    simpa only [p, ite_true] using h
  have hm := hasSum_pair hp hq
  rw [mul_one] at hm
  apply hm.congr_fun
  rintro ⟨y,z⟩
  rw [Function.comp_apply, prefix_append, append_product]
  unfold p
  split
  · rename_i h; subst y; rfl
  rw [zero_mul]

lemma sequence_prefix (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (R : ℕ) (x : Fin R → ℕ) :
    HasSum (fun y => if truncate R y = x then poissonSequence a y else 0)
      (poissonVector (fun i => a i.val) x) := by
  have h := (cutoff_tendsto hs).mul_const (poissonVector (fun i => a i.val) x)
  rw [one_mul] at h
  refine support_limit ?_ ?_ ?_ h
  · intro y
    split
    · exact sequence_nonneg ha _
    exact le_rfl
  · intro y hy
    split at hy
    · exact sequence_support a _ hy
    contradiction
  filter_upwards [eventually_ge_atTop R] with K hK
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hK
  apply ((prefix_vector a R L x).mul_left (cutoffFactor a (R+L))).congr_fun
  intro y
  rw [Function.comp_apply, sequence_pad, mul_ite, mul_zero]

end Histogram

theorem full_poisson (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    HasSum (poissonSequence a) 1 ∧
    ∀ (R : ℕ) (x : Fin R → ℕ),
      HasSum (fun y : ℕ → ℕ => if (fun i : Fin R => y i.val) = x then poissonSequence a y else 0)
        (poissonVector (fun i : Fin R => a i.val) x) := by
  exact ⟨Histogram.sequence_sum ha hs, Histogram.sequence_prefix ha hs⟩

end

end CliqueSubdivisions
