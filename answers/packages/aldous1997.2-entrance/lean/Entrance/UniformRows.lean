module

public import Entrance.Avoidance
public import Entrance.Profiles

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Homogeneous

open Avoidance

/-- Independent trials indexed by unordered pairs. The graph discards loops. -/
theorem law (n : ℕ) (a q : ℝ) (hq : 0 < q) :
    ∃ ν, EdgeLaw (fun _ : Fin n => a) q ν := by
  let W := fun _ : Sym2 (Fin n) => a*a
  let G := fun S : Finset (Sym2 (Fin n)) => SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
  let endpts := fun e : Fin n × Fin n => Sym2.mk e.1 e.2
  refine ⟨fun F => weight (draw W q) (fun S => G S = F), ?_, ?_⟩
  · intro F
    refine sum_nonneg fun S _ => ite_nonneg ?_ le_rfl
    exact mul_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le (mul_self_nonneg a)))))
      (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  intro H hH
  have inj : Set.InjOn endpts (H : Set _) := by
    rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (hH _ hi hk).elim
  have iff (S : Finset (Sym2 (Fin n))) :
      avoidsEdges (G S) H ↔ ∀ i ∈ H.image endpts, i ∉ S := by
    unfold avoidsEdges
    rw [forall_mem_image]
    refine forall_congr' fun e => forall_congr' fun he => ?_
    have hne : e.1 ≠ e.2 := by
      intro hij
      have hswap : e.swap = e := Prod.ext hij.symm hij
      exact hH _ he (hswap ▸ he)
    simp [G, SimpleGraph.fromEdgeSet_adj, hne, endpts]
  have he := weight_eval (draw W q) G
    (fun F => if avoidsEdges F H then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero, iff] at he
  refine he.trans ?_
  convert draw_avoid W q (H.image endpts) using 1
  · apply sum_congr rfl
    intro i _
    congr 1
  · simp [W, card_image_of_injOn inj]

end Homogeneous

/-- A homogeneous reference sequence with a cube number of vertices in each row. See `cor:reference`. -/
theorem uniformExample (t : ℝ) : ∃ A : GraphArray, Scaling A t ∧
    ∀ n, A.N n = (n+1)^3 ∧ ∀ i, A.x n i = 1 / ((n:ℝ)+1)^2 := by
  let q := fun n : ℕ => max 1 ((n:ℝ)+1+t)
  have hq (n : ℕ) : 0 < q n := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let N := fun n : ℕ => (n+1)^3
  let x := fun n : ℕ => fun _ : Fin (N n) => (1 : ℝ) / ((n:ℝ)+1)^2
  have hN (n : ℕ) : 0 < N n := by unfold N; positivity
  have hx (n : ℕ) (i : Fin (N n)) : 0 < x n i := by unfold x; positivity
  choose ν law using fun n => Homogeneous.law (N n) (1 / ((n:ℝ)+1)^2) (q n) (hq n)
  let A : GraphArray := ⟨N,x,q,ν,hN,hx,hq,law⟩
  have mom (n k : ℕ) : moment k (A.x n) = ((n:ℝ)+1)^3 * (1 / ((n:ℝ)+1)^2)^k := by
    change moment k (x n) = _
    simp [x, moment, N]
  have mx (n : ℕ) : largest (A.x n) = 1 / ((n:ℝ)+1)^2 := by
    rw [← ranked_zero (A.pos n), ranked, dite_eq_left (A.row n)]
  refine ⟨A, ⟨?_, ?_, ?_⟩, fun n => ⟨rfl, fun _ => rfl⟩⟩
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    simp only [mom]
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-t))] with n hn
    change t = q n - 1 / moment 2 (A.x n)
    rw [mom, show q n = (n:ℝ)+1+t from max_eq_right (by linarith)]
    field_simp
    ring
  · refine tendsto_one_div_add_atTop_nhds_zero_nat.congr' (Eventually.of_forall fun n => ?_)
    simp only [mx, mom]
    field_simp

end Entrance
