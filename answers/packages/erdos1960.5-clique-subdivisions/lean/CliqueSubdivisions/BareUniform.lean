module

public import CliqueSubdivisions.BareFull
public import CliqueSubdivisions.BarePoissonSum

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

open Histogram

variable {d n R : ℕ} {z : ℝ}

private lemma supply_sum (hd : 4 ≤ d) (hr : n ≤ R) (S : EdgeSet n) :
    supply (host S) d = ∑ i : Fin R,
      if d ≤ i.val + 4 then coreCounts S i.val else 0 := by
  let A := core (host S)
  let u (v : Fin n) := (nbr (host S) A v).card
  symm
  calc
    _ = ∑ i : Fin R, ∑ v ∈ A, if u v = i.val+4 ∧ d ≤ i.val+4 then 1 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : d ≤ i.val+4
      · simp only [coreCounts, hi, card_filter, A, u, ite_true, and_true]
      · simp [hi]
    _ = _ := by
      rw [sum_comm, supply, card_filter]
      refine sum_congr rfl fun v _ => ?_
      have hu : u v ≤ n := by simpa [u] using card_le_univ (nbr (host S) A v)
      change _ = if d ≤ u v then 1 else 0
      by_cases h : d ≤ u v
      · let j : Fin R := ⟨u v - 4, by omega⟩
        have hj : u v = j.val + 4 := by unfold j; simp only; omega
        rw [sum_eq_single j, ite_eq_left h]
        · exact ite_eq_left ⟨hj, by omega⟩
        · intro i _ hi
          exact ite_eq_right fun h' => hi (Fin.ext (by omega))
        · simp
      · rw [ite_eq_right h]
        exact sum_eq_zero fun i _ => ite_eq_right (by omega)

lemma shifted_atoms (z : ℝ) (d : ℕ) :
    HasSum (fun i => poissonAtom z (i+d)) (tail z d) := by
  apply (hasSum_nat_add_iff (f:=poissonAtom z) d).mpr
  change HasSum (poissonAtom z) ((1 - ∑ i ∈ range d, poissonAtom z i) + _)
  rw [sub_add_cancel]
  exact atom_sum z

private lemma selected_means (hd : 4 ≤ d) (n : ℕ) (z : ℝ) :
    HasSum (fun i => if d ≤ i+4 then degreeRates n z i else 0) (n * tail z d) := by
  let f (i : ℕ) := if d ≤ i+4 then degreeRates n z i else 0
  have h : ∑ i ∈ range (d-4), f i = 0 := by
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (by have := mem_range.mp hi; omega)
  have he := (hasSum_nat_add_iff (f:=f) (g:=(n:ℝ)*tail z d) (d-4))
  rw [h, add_zero] at he
  apply he.mp
  apply ((shifted_atoms z d).mul_left (n:ℝ)).congr_fun
  intro i
  unfold f
  rw [ite_eq_left (by omega), degreeRates, show i+(d-4)+4 = i+d by omega]

private lemma finite_tail (hd : 4 ≤ d) (hr : n ≤ R) (b : ℕ) (w : EdgeSet n → ℝ)
    (hz : 0 < z) :
    |prob w (hubs d b) - tail (∑ i ∈ range R, if d ≤ i+4 then degreeRates n z i else 0) b| ≤
    2*(variation (graphMass w) (poissonSequence (degreeRates n z)) +
      ((∑' i, degreeRates n z i) - ∑ i ∈ range R, degreeRates n z i)) := by
  let a (i : Fin R) := degreeRates n z i.val
  let q (i : Fin R) := d ≤ i.val+4
  let E (y : ℕ → ℕ) := b ≤ ∑ i : Fin R, if q i then y i.val else 0
  let p := extendMass (poissonVector a)
  have hp : Summable p := (extend_sum_mass (vector_sum a)).summable
  have ht : HasSum (fun y => if E y then p y else 0)
      (tail (∑ i, if q i then a i else 0) b) := by
    apply (extend_sum_mass (selected_tail a q b)).congr_fun
    intro y
    by_cases hy : BoundedBy R y
    · simp only [p, extendMass, hy, ite_true]
      rfl
    · simp [p, extendMass, hy]
  have he : hubs d b = (fun S : EdgeSet n => E (coreCounts S)) := by
    funext S
    rw [hubs, supply_sum hd hr]
  rw [he, ← Fin.sum_univ_eq_sum_range (fun i => if d ≤ i+4 then degreeRates n z i else 0)]
  refine (Marginal.event_bound w E hp (ht.congr_fun
    (fun y => by by_cases h : E y <;> simp [h]))).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hs := degree_summable n z
  have ha := degree_nonneg n hz
  refine (variation_triangle (Marginal.graph_sum w).summable (sequence_sum ha hs).summable hp).trans
    (add_le_add le_rfl ?_)
  rw [show variation (poissonSequence (degreeRates n z)) p =
      variation p (poissonSequence (degreeRates n z)) by simp only [variation, abs_sub_comm]]
  exact variation_sequence ha hs R

theorem supply_tail_error {n d : ℕ} (hd : 4 ≤ d) (b : ℕ) (w : EdgeSet n → ℝ)
    {z : ℝ} (hz : 0 < z) :
    |prob w (hubs d b) - tail (n * tail z d) b| ≤
      2 * variation (graphMass w) (poissonSequence (degreeRates n z)) := by
  have hc : Continuous (fun a => tail a b) := by unfold tail; fun_prop
  have h₁ := ((hc.tendsto _).comp (selected_means hd n z).tendsto_sum_nat).const_sub
    (prob w (hubs d b))
  let v := variation (graphMass w) (poissonSequence (degreeRates n z))
  have h₂ := ((((degree_summable n z).hasSum.tendsto_sum_nat.const_sub
    (∑' i, degreeRates n z i)).const_add v).const_mul 2)
  rw [sub_self, add_zero] at h₂
  refine le_of_tendsto_of_tendsto h₁.abs h₂ ?_
  filter_upwards [eventually_ge_atTop n] with R hr
  exact finite_tail hd hr b w hz

end Bare
end CliqueSubdivisions
