module

public import BalanceThresholds.Positive

@[expose] public section
open Finset

namespace BalanceThresholds.Network

variable {V E : Type} (N : Network V E ℤˣ) [Fintype E] [DecidableEq E]

theorem cut_iff {T : Finset E} {e d : E} :
    d ∈ N.cut T e ↔ ¬ N.Linked (T.erase e) (N.src d) (N.dst d) := by
  classical
  simp [cut]

/-- Putting the only negative sign on the removed edge makes every other
    crossing edge a negative fundamental chord. See `lem:negative`. -/
theorem one_negative {T : Finset E} {e : E} (tree : N.Forest T) (he : e ∈ T) :
    let M := N.resign (fun d => if d = e then -1 else 1)
    ∃ x, T ⊆ M.satisfied x ∧ M.negativeThrough T e x = (N.cut T e).erase e := by
  classical
  let M := N.resign (fun d => if d = e then -1 else 1)
  let P := N.Linked (T.erase e) (N.src e)
  let x := fun a => if P a then (-1 : ℤˣ) else 1
  have sub : T ⊆ M.satisfied x := by
    intro d hd
    rw [M.satisfies]
    change x (N.src d) * (if d = e then -1 else 1) = x (N.dst d)
    by_cases eq : d = e
    · subst d
      have self : P (N.src e) := .refl _
      have diff : ¬ P (N.dst e) := tree.2 _ he
      simp [x, self, diff]
    · have same : P (N.src d) ↔ P (N.dst d) := N.through (N.endpoints (mem_erase.mpr ⟨eq, hd⟩))
      simp [x, eq, same]
  refine ⟨x, sub, ?_⟩
  change M.negativeThrough T e x = _
  ext d
  rw [M.negative_iff, mem_erase, N.cut_iff]
  constructor
  · exact fun ⟨fail, sep⟩ => ⟨fun eq => fail (sub (eq.symm ▸ he)), sep⟩
  · rintro ⟨ne, sep⟩
    refine ⟨?_, sep⟩
    rw [M.satisfies]
    change x (N.src d) * (if d = e then -1 else 1) ≠ x (N.dst d)
    have opp : P (N.src d) ↔ ¬ P (N.dst d) := N.crosses (tree.1 d) sep
    have minus : (-1 : ℤˣ) ≠ 1 := by decide
    by_cases out : P (N.dst d) <;> simp [x, ne, opp, out, minus, Ne.symm minus]

/-- Across signings the exact uniform test is the maximum fundamental cut
    size minus one. See `thm:bond`. -/
theorem all_signings {k : ℕ} (hk : 1 ≤ k) :
    (∀ (s : E → ℤˣ) (C : Finset (Finset E)) (w : Finset E → ℝ),
      Nested C → (∀ S ∈ C, 0 ≤ w S) →
      optimum (N.resign s).satisfied C w ≤ (k : ℝ) * area (N.resign s).satisfied C w) ↔
    N.BondBound (k+1) := by
  constructor
  · intro bound T e tree he
    let s := fun d => if d = e then (-1 : ℤˣ) else 1
    obtain ⟨x, hx, eq⟩ := N.one_negative tree he
    have cap := ((N.resign s).weighted_iff_congestion hk).mp (bound s) T e x tree he hx
    have mem : e ∈ N.cut T e := N.cut_iff.mpr (tree.2 _ he)
    change (N.resign s).negativeThrough T e x = _ at eq
    rw [eq, card_erase_of_mem mem] at cap
    omega
  · intro bound s
    apply ((N.resign s).weighted_iff_congestion hk).mpr
    intro T e x tree he hx
    have mem : e ∈ N.cut T e := N.cut_iff.mpr (tree.2 _ he)
    have cap := bound T e tree he
    have sub : (N.resign s).negativeThrough T e x ⊆ (N.cut T e).erase e := by
      intro d hd
      obtain ⟨bad, sep⟩ := (N.resign s).negative_iff.mp hd
      exact mem_erase.mpr ⟨fun eq => bad (hx (eq.symm ▸ he)), N.cut_iff.mpr sep⟩
    apply le_trans (card_le_card sub)
    rw [card_erase_of_mem mem]
    omega

end BalanceThresholds.Network
