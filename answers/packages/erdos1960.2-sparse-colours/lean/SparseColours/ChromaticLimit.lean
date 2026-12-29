module

public import SparseColours.ChromaticOrder

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {q : ℕ} [NeZero q] {u : ℝ} {m : ℕ → ℕ}

open Filter Topology

lemma right_law (hq : 3 ≤ q)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0))) :
    Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u) ↔
      Tendsto (fun n => failureProb (Fin n) q 0 (m n)) atTop (𝓝 u) := by
  have hh := right_colours hq hm
  constructor
  · intro h
    rw [← add_zero u]
    refine (h.add hh).congr' ?_
    filter_upwards [eventual_capacity hm] with n hn
    rw [palette_diff hn,sub_add_cancel]
  · intro h
    rw [← sub_zero u]
    exact (h.sub hh).congr' ((eventual_capacity hm).mono fun _ hn => (palette_diff hn).symm)

lemma left_law (hq : 3 ≤ q)
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0))) :
    Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 (1-u)) ↔
      Tendsto (fun n => failureProb (Fin n) q 0 (m n)) atTop (𝓝 u) := by
  have : NeZero (q-1) := ⟨by omega⟩
  have hh := left_colours hq hm (left_strict hq)
  constructor
  · intro h
    have he := hh.sub h
    rw [sub_sub_cancel] at he
    refine he.congr' ?_
    filter_upwards [eventual_capacity hm] with n hn
    rw [chromatic_eq hq hn,sub_sub_cancel]
  · intro h
    exact (hh.sub h).congr' ((eventual_capacity hm).mono fun _ hn => (chromatic_eq hq hn).symm)

theorem critical_choices (q : ℕ) [NeZero q] (hq : 3 ≤ q) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0))) :
    Tendsto (fun n => chromaticProb n (m n) q + chromaticProb n (m n) (q+1)) atTop (𝓝 1) ∧
    (Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n 0) / Real.sqrt n) atTop atBot) ∧
    (Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 1) ↔
      Tendsto (fun n => ((m n:ℝ) - meanAt q n 0) / Real.sqrt n) atTop atTop) ∧
    ∀ u : ℝ, 0 < u → u < 1 →
      (Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u) ↔
        Tendsto (fun n => ((m n:ℝ) - crossingQuantile (Fin n) q 0 u) /
          Real.sqrt n) atTop (𝓝 0)) := by
  have : NeZero (q-1) := ⟨by omega⟩
  have hr : ∀ᶠ n : ℕ in atTop, 0 ≤ (0:ℕ)*n := .of_forall (fun _ => Nat.zero_le _)
  have hv := critical_extremes q hq 0 (r:=fun _ => 0) (m:=m) hr
  have hh := left_law (u:=0) hq hm
  rw [sub_zero] at hh
  refine ⟨?_,hh.trans hv.1,(right_law hq hm).trans hv.2,fun u hu hu' =>
    (right_law hq hm).trans (critical_interior q hq 0 (r:=fun _ => 0) hr hu hu')⟩
  have he := (left_colours hq hm (left_strict hq)).sub (right_colours hq hm)
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventual_capacity hm] with n hn
  rw [chromatic_eq hq hn,palette_diff hn,sub_add_sub_cancel]

theorem critical_mixture (q : ℕ) [NeZero q] (hq : 3 ≤ q) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n.choose 2) ∧
      Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 (threshold q 0)) ∧
      Tendsto (fun n => chromaticProb n (m n) q) atTop (𝓝 (1-u)) ∧
      Tendsto (fun n => chromaticProb n (m n) (q+1)) atTop (𝓝 u) := by
  obtain ⟨m,h₁,h₂,h₃⟩ := critical_probabilities q hq le_rfl hu hu' (r:=fun _ => 0) empty_density
  exact ⟨m,h₁,h₂,(left_law hq h₂).mpr h₃,(right_law hq h₂).mpr h₃⟩

theorem floor_chromatic (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ chromaticProb n ⌊threshold q 0 * n⌋₊ (q+1) := by
  obtain ⟨c,hc,h⟩ := floor_probability q hq 0
  have hm := budget_limit (threshold_nn hq (s:=0) le_rfl)
  have hh := (right_colours hq hm).eventually_lt_const (half_pos hc)
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hh,eventual_capacity hm,h] with n hn hn' he
  unfold budget at hn' hn
  rw [palette_diff (q:=q) hn']
  specialize he 0 le_rfl (by simp)
  simp only [zero_mul,Nat.floor_zero] at he
  linarith only [he,hn]

end SparseColours.Occ
