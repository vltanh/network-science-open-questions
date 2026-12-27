module

public import BalancedBlocks.Rank

@[expose] public section
open Finset Module Filter
open scoped Classical Topology
noncomputable section

namespace BalancedBlocks

variable {V E C : Type} [Fintype E] [Fintype C]

namespace Net

variable (G : Net V E)

theorem degree_pos (h : G.Connected) {x t : V} (hne : x ≠ t) : 0 < G.deg x := by
  have edge : ∃ e, G.src e = x ∨ G.dst e = x := by
    by_contra! neg
    let u : V → ℝ := fun y => if y = x then 1 else 0
    have same : ∀ e, u (G.src e) = u (G.dst e) := by
      intro e
      simp [u, (neg e).1, (neg e).2]
    have eq := h u same x t
    simp [u, hne.symm] at eq
  obtain ⟨e, he⟩ := edge
  unfold deg nbr
  apply sum_pos'
  · intro f _
    split_ifs <;> norm_num
  · refine ⟨e, mem_univ _, ?_⟩
    rcases he with ha | ha <;> rw [ite_eq_left ha] <;> split_ifs <;> norm_num

theorem nbr_const (x : V) (c : ℝ) : G.nbr x (fun _ => c) = G.deg x * c := by
  simp [deg, nbr, sum_mul, add_mul, ite_mul]

theorem nbr_mono (x : V) {u v : V → ℝ} (h : ∀ y, u y ≤ v y) : G.nbr x u ≤ G.nbr x v := by
  refine sum_le_sum fun e _ => add_le_add ?_ ?_
  · split_ifs <;> first | apply h | exact le_rfl
  · split_ifs <;> first | apply h | exact le_rfl

variable [Fintype V]

theorem degree_sum : ∑ x, G.deg x = 2 * (Fintype.card E : ℝ) := by
  unfold deg nbr
  rw [sum_comm]
  simp [sum_add_distrib]
  ring

def lap (u : V → ℝ) (x : V) : ℝ := G.deg x * u x - G.nbr x u

omit [Fintype V] in
private theorem lap_sum (u : V → ℝ) (x : V) :
    G.lap u x = ∑ e, ((if G.src e = x then G.grad u e else 0) -
      (if G.dst e = x then G.grad u e else 0)) := by
  simp only [lap, deg, nbr, grad, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs with a b c
  · rw [a, b]; ring
  · rw [a]; ring
  · rw [c]; ring
  · ring

theorem green (u v : V → ℝ) : ∑ x, v x * G.lap u x = ∑ e, G.grad v e * G.grad u e := by
  simp_rw [G.lap_sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by
    simp [mul_sub, mul_ite, sum_sub_distrib, grad]
    ring

private def grounded (t : V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun u x := if x = t then u x else G.lap u x
  map_add' := by
    intro u v
    ext x
    simp only [Pi.add_apply, G.lap_sum, grad]
    by_cases hx : x = t
    · simp [hx]
    simp only [ite_eq_right hx, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  map_smul' := by
    intro c u
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, G.lap_sum, grad]
    by_cases hx : x = t
    · simp [hx]
    simp only [ite_eq_right hx, mul_sum]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring

theorem poisson (h : G.Connected) (t : V) :
    ∃ u : V → ℝ, u t = 0 ∧ (∀ x, x ≠ t → G.lap u x = G.deg x) ∧ ∀ x, 0 ≤ u x := by
  have inj : Function.Injective (G.grounded t) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have ut : u t = 0 := by simpa [grounded] using congrFun hu t
    have zero : ∑ e, G.grad u e * G.grad u e = 0 := by
      rw [← G.green]
      refine sum_eq_zero fun x _ => ?_
      by_cases hx : x = t
      · simp [hx, ut]
      have hx' : G.lap u x = 0 := by simpa [grounded, hx] using congrFun hu x
      simp [hx']
    have same := h u (fun e => sub_eq_zero.mp (zero_squares zero e))
    exact funext fun x => (same x t).trans ut
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective inj (fun x => if x = t then 0 else G.deg x)
  have ut : u t = 0 := by simpa [grounded] using congrFun hu t
  have eq (x : V) (hx : x ≠ t) : G.lap u x = G.deg x := by
    simpa [grounded, hx] using congrFun hu x
  refine ⟨u, ut, eq, fun x => ?_⟩
  obtain ⟨y, _, hy⟩ := exists_min_image univ u ⟨t, mem_univ t⟩
  suffices hyt : y = t by simpa [hyt, ut] using hy x (mem_univ x)
  by_contra hy'
  have pos := G.degree_pos h hy'
  have le := G.nbr_mono y (u := fun _ => u y) (v := u) (fun z => hy z (mem_univ z))
  rw [G.nbr_const] at le
  have he := eq y hy'
  unfold lap at he
  linarith

end Net

end BalancedBlocks
