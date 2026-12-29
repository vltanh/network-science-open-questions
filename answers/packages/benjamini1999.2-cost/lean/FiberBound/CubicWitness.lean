module

public import FiberBound.CubicBall
public import FiberBound.CubicLines
public import FiberBound.CubicTransport
public import FiberBound.VAverage
public import FiberBound.Four

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Cubic

open Lines

/-- Companion Proposition 15 `prop:decagonInvariant`.
Packing the fiber costs and cutting periodic lines give the invariant threshold 12/5. -/
theorem decagonInvariant {G : Type} [Group G] (e : G ≃ Corner) (S : Finset G)
    (he : decagonChart e S) :
    IsLUB (periodicDecagon e) (12/5) ∧ IsLUB (lawScores joined e) (12/5) ∧
    IsLUB (bondScores joined e S) (12/5) := by
  let _ : Countable TreeNode := base_countable Direction
  have h₁ : periodicDecagon e ⊆ lawScores joined e := Virtual.Period.lists_sub e
  have hu := Cost.law_upper he
  have hp : IsLUB (periodicDecagon e) (12/5) := by
    refine ⟨fun _ hx => hu (h₁ hx),?_⟩
    intro y hy
    by_contra! hc
    have ht : 0 < 48 - 20 * y := by linarith
    obtain ⟨n,hn⟩ := exists_nat_gt (8 / (48 - 20*y))
    have hnp : 0 < (n:ℝ) := lt_trans (by positivity) hn
    let _ : NeZero n := ⟨(by exact_mod_cast hnp.ne')⟩
    have hm := hy (Virtual.Period.liftPeriodic he (cluster (n := n)) cluster_cells
      (cluster_shift n))
    rw [div_le_iff₀ (by positivity)] at hm
    have hh := (degree_total (n := n)).trans hm
    simp [Seat,Point] at hh
    rw [div_lt_iff₀ ht] at hn
    linarith
  have hl : IsLUB (lawScores joined e) (12/5) :=
    ⟨hu,fun _ ht => hp.2 (fun _ hz => ht (h₁ hz))⟩
  exact ⟨hp,hl,bond_lub he.1 hl⟩

/-- Companion Theorem 4 `thm:degreeThree`.
The decagon graph is cubic with boundary infimum 6/11 and bond threshold 12/5. -/
theorem degreeThree :
    Countable Corner ∧ Infinite Corner ∧
    ∃ (G : Type) (_ : Group G) (e : G ≃ Corner) (S : Finset G),
      decagonChart e S ∧ S.card = 3 ∧ IsGLB (boundaryRatios e S) (6/11) ∧
      IsLUB (finiteScores joined) (27/11) ∧ IsLUB (bondScores joined e S) (12/5) ∧
      12/5 ∉ bondScores joined e S ∧ 12/5 < (S.card:ℝ) - 6/11 := by
  obtain ⟨G,g,e,S,he,hS⟩ := decagonModel
  let _ : Countable TreeNode := base_countable Direction
  let _ : Infinite Corner := he.1.infinite decagonFinite (by rw [hS];norm_num)
  have hb := (decagonInvariant e S he).2.2
  have hi := (isoperimetry _ _ _ he.1 _).mp decagonFinite
  rw [hS] at hi
  norm_num at hi
  refine ⟨inferInstance,inferInstance,G,g,e,S,he,hS,hi,decagonFinite,hb,?_,?_⟩
  · intro hp
    obtain ⟨c,hc,h⟩ := nonattainment _ _ _ he.1 _ hp
    exact h.not_ge (hb.1 hc)
  · rw [hS]
    norm_num

end Cubic

end FiberBound
