module

public import BalanceThresholds.Mass

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {E V : Type} (N : Network V E ℤˣ) [Fintype E] [DecidableEq E]
  {T S : Finset E} {k : ℕ} {x : V → ℤˣ}

theorem chord_load (hk : 1 ≤ k) (hx : T ⊆ N.satisfied x)
    (cap : ∀ f ∈ T, #(S ∩ N.negativeThrough T f x) ≤ k) (e : E) :
    load (S \ N.satisfied x) (N.fundamental T) e ≤ k := by
  unfold load
  by_cases inside : e ∈ T
  · refine le_trans (card_le_card ?_) (cap e inside)
    intro d hd
    obtain ⟨mem, use⟩ := mem_filter.mp hd
    obtain ⟨hs, fail⟩ := mem_sdiff.mp mem
    have ne : e ≠ d := fun h => fail (h ▸ hx inside)
    exact mem_inter.mpr ⟨hs, N.negative_iff.mpr
      ⟨fail, ((N.on_fundamental.mp use).resolve_left ne).2⟩⟩
  · refine le_trans (card_le_card (t := {e}) ?_) ?_
    · intro d hd
      apply mem_singleton.mpr
      exact ((N.on_fundamental.mp (mem_filter.mp hd).2).resolve_right (fun h => inside h.1)).symm
    · rwa [card_singleton]

variable {C : Finset (Finset E)} {width : Finset E → ℝ}

/-- The weights assigned to the negative fundamental cycles give an
    explicit lower bound within the observed congestion factor of the
    forest assignment. See `thm:certified`. -/
theorem forest_certificate (hk : 1 ≤ k) (tree : N.Forest T) (hx : T ⊆ N.satisfied x)
    (hp : N.Prefix T C) (hw : ∀ S ∈ C, 0 ≤ width S)
    (cap : ∀ S ∈ C, ∀ f ∈ T, #(S ∩ N.negativeThrough T f x) ≤ k) :
    let M := ∑ S ∈ C, width S * ∑ d ∈ S \ N.satisfied x,
      mass (S \ N.satisfied x) (N.fundamental T) d
    M ≤ area N.satisfied C width ∧ area N.satisfied C width ≤ optimum N.satisfied C width ∧
      optimum N.satisfied C width ≤ loss N.satisfied C width x ∧
      loss N.satisfied C width x ≤ (k : ℝ) * M := by
  dsimp only
  refine ⟨?_, area_le _ hw, optimum_le _ _ _ _, ?_⟩
  · exact packed_area C width (fun S => S \ N.satisfied x) (N.fundamental T)
      (fun S => mass (S \ N.satisfied x) (N.fundamental T)) hw
      (fun _ hs _ hd => N.inside_layer hp hs (mem_sdiff.mp hd).1)
      (fun _ _ _ hd => (N.fundamental_obstruction tree hx (mem_sdiff.mp hd).2).1)
      (fun _ _ _ _ => mass_nonneg _ _ _) (fun _ _ _ _ => mass_capacity _ _ _)
  · unfold loss
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro S hs
    rw [mul_left_comm, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hw S hs)
    have count : (↑(#(S \ N.satisfied x)) : ℝ) = ∑ _d ∈ S \ N.satisfied x, (1 : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one]
    rw [count]
    exact sum_le_sum fun d hd => mass_pays hd (N.on_fundamental.mpr (Or.inl rfl))
      (fun f _ => N.chord_load hk hx (cap S hs) f)

end BalanceThresholds.Network
