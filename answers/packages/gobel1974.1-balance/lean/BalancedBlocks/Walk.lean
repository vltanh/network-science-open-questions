module

public import BalancedBlocks.Dirichlet
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

/-- The finite-horizon expectations converge to the hitting time. See `thm:limit`. -/
theorem hit_limit (G : Net V E) (h : G.Connected) (t x : V) :
    Tendsto (fun n => G.stopped t n x) atTop (𝓝 (G.hit t x)) := by
  have mono : Monotone (fun n => G.stopped t n x) := by
    apply monotone_nat_of_le_succ
    intro n
    change G.stopped t n x ≤ G.stopped t (n + 1) x
    induction n generalizing x with
    | zero => simp [Net.stopped, Net.nbr]; split <;> norm_num
    | succ n ih =>
      simp only [Net.stopped]
      split
      · exact le_rfl
      next hx =>
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (G.nbr_mono x ih) (G.degree_pos h hx).le)
  obtain ⟨u, ut, eq, pos⟩ := G.poisson h t
  refine tendsto_atTop_ciSup mono ⟨u x, ?_⟩
  rintro _ ⟨n, rfl⟩
  clear mono
  change G.stopped t n x ≤ u x
  induction n generalizing x with
  | zero => exact pos x
  | succ n ih =>
    rw [Net.stopped]
    split
    · exact pos x
    next hx =>
      have e := eq x hx
      unfold Net.lap at e
      have bound : G.nbr x (G.stopped t n) ≤ G.nbr x u := G.nbr_mono x ih
      rw [← le_sub_iff_add_le', div_le_iff₀ (G.degree_pos h hx)]
      linarith

namespace Net

variable (G : Net V E)

theorem self_hit (h : G.Connected) (t : V) : G.hit t t = 0 := by
  apply tendsto_nhds_unique (hit_limit G h t t)
  have hz : (fun n => G.stopped t n t) = (fun _ => 0) := by
    funext n
    cases n <;> simp [stopped]
  rw [hz]
  exact tendsto_const_nhds

theorem hit_lap (h : G.Connected) (t x : V) (hx : x ≠ t) : G.lap (G.hit t) x = G.deg x := by
  have nbrlim : Tendsto (fun n => G.nbr x (G.stopped t n)) atTop (𝓝 (G.nbr x (G.hit t))) := by
    unfold nbr
    apply tendsto_finsetSum
    intro e _
    apply Tendsto.add
    · by_cases he : G.src e = x
      · simpa [he] using hit_limit G h t (G.dst e)
      · simp only [ite_eq_right he]; exact tendsto_const_nhds
    · by_cases he : G.dst e = x
      · simpa [he] using hit_limit G h t (G.src e)
      · simp only [ite_eq_right he]; exact tendsto_const_nhds
  have tail : Tendsto (fun n => G.stopped t (n+1) x) atTop (𝓝 (G.hit t x)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (hit_limit G h t x)
  simp only [stopped, ite_eq_right hx] at tail
  have e := tendsto_nhds_unique tail
    ((tendsto_const_nhds (x := (1 : ℝ))).add (nbrlim.div_const (G.deg x)))
  have d := G.degree_pos h hx
  field_simp at e
  unfold lap
  linarith

theorem hit_weak (h : G.Connected) (t : V) (u : V → ℝ) :
    ∑ e, G.grad u e * G.grad (G.hit t) e =
    (∑ x, u x * G.deg x) - 2 * (Fintype.card E : ℝ) * u t := by
  let v : V → ℝ := fun x => u x - u t
  have same (e : E) : G.grad u e = G.grad v e := by simp [v, grad]
  simp_rw [same]
  rw [← G.green]
  calc
    _ = ∑ x, v x * G.deg x := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = t
      · simp [hx, v]
      · rw [G.hit_lap h t x hx]
    _ = _ := by simp only [v, sub_mul, sum_sub_distrib, ← mul_sum, G.degree_sum]; ring

end Net

end BalancedBlocks
