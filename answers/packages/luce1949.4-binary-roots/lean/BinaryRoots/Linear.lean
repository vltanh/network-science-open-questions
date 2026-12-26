module

public import BinaryRoots.Split

public section

open Matrix

namespace BinaryRoots

variable {V : Type*} [Fintype V] {X Y B D : Matrix V V ℝ}

lemma adjacent (hs : Xᵀ = X) (u v : V → ℝ) :
    u ⬝ᵥ X *ᵥ v = (X *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hs]

lemma symmetric_kills_kernel (hs : Xᵀ = X) (hx : X * X = B) {v : V → ℝ}
    (hv : B *ᵥ v = 0) : X *ᵥ v = 0 := by
  have hz : (X *ᵥ v) ⬝ᵥ X *ᵥ v = 0 := by
    rw [← adjacent hs, mulVec_mulVec, hx, hv, dotProduct_zero]
  have hp := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun i _ => mul_self_nonneg ((X *ᵥ v) i))).mp hz
  exact funext fun i => mul_self_eq_zero.mp (hp i (by simp))

lemma commutes_square (hx : X * X = B) : Commute X B := by
  rw [← hx]
  exact (Commute.refl X).mul_right (Commute.refl X)

/-- The linear equations use only the given square. -/
theorem root_constraints (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) : Constraints B (X - Y) := by
  have hs := forced_symmetry hX hx hg hf
  have ht := forced_symmetry hY hy hg hf
  have h₁ := degree_of_symmetric hX hs hx
  have h₂ := degree_of_symmetric hY ht hy
  refine ⟨by rw [transpose_sub, hs, ht], fun i => by simp [hX.2, hY.2],
    (commutes_square hx).sub_left (commutes_square hy), ?_, ?_, ?_⟩
  · rw [Matrix.sub_mulVec, h₁, h₂, sub_self]
  · rw [Matrix.sub_mulVec, ← h₁, mulVec_mulVec, hx, h₁, ← h₂, mulVec_mulVec, hy, sub_self]
  · intro v hv
    rw [Matrix.sub_mulVec, symmetric_kills_kernel hs hx hv, symmetric_kills_kernel ht hy hv,
      sub_self]

/-- The binary values on any detecting coordinate set encode the roots. -/
theorem count_roots (hg : excess B = 0) (hf : FewZeros B)
    {F : Finset (V × V)} (hF : Detects B F) :
    Nat.card {X : Matrix V V ℝ // Binary X ∧ X * X = B} ≤ 2 ^ F.card := by
  classical
  let R := {X : Matrix V V ℝ // Binary X ∧ X * X = B}
  let f : R → (↥F → Bool) := fun A p => decide (A.val p.val.1 p.val.2 = 0)
  have hi : Function.Injective f := by
    intro A C he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hF _ (root_constraints A.property.1 C.property.1 A.property.2 C.property.2 hg hf)
    intro p hp
    have e : A.val p.1 p.2 = 0 ↔ C.val p.1 p.2 = 0 := by
      simpa [f] using congrFun he ⟨p, hp⟩
    rw [Matrix.sub_apply, sub_eq_zero]
    rcases A.property.1.1 p.1 p.2 with h | h
    · rw [h, e.mp h]
    rcases C.property.1.1 p.1 p.2 with k | k
    · rw [e.mpr k, k]
    rw [h, k]
  simpa [Nat.card_fun, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hi

variable [DecidableEq V]

lemma power_swap (hc : Commute X B) (k : ℕ) (v : V → ℝ) :
    X *ᵥ B ^ k *ᵥ v = B ^ k *ᵥ X *ᵥ v := by
  rw [mulVec_mulVec, (hc.pow_right k).eq, mulVec_mulVec]

/-- Every column of a difference lies in the complement of the known subspace. -/
theorem constraints_range (hd : Constraints B D) (v : V → ℝ) :
    Residual B (D *ᵥ v) := by
  obtain ⟨hs, _, hc, ho, hg, hk⟩ := hd
  refine ⟨fun k => ?_, fun k => ?_, fun w hw => ?_⟩
  · rw [adjacent hs, power_swap hc, ho, mulVec_zero, zero_dotProduct]
  · rw [adjacent hs, power_swap hc, hg, mulVec_zero, zero_dotProduct]
  · rw [adjacent hs, hk w hw, zero_dotProduct]

lemma preserves_residual (hX : Binary X) (hs : Xᵀ = X) (hx : X * X = B)
    {v : V → ℝ} (hv : Residual B v) : Residual B (X *ᵥ v) := by
  have hc := commutes_square hx
  have hd := degree_of_symmetric hX hs hx
  refine ⟨fun k => ?_, fun k => ?_, fun w hw => ?_⟩
  · rw [adjacent hs, power_swap hc, hd]
    exact hv.2.1 k
  · rw [adjacent hs, power_swap hc, ← hd, mulVec_mulVec _ X X, hx, mulVec_mulVec, ← pow_succ]
    exact hv.1 (k + 1)
  · rw [adjacent hs, symmetric_kills_kernel hs hx hw, zero_dotProduct]

end BinaryRoots
