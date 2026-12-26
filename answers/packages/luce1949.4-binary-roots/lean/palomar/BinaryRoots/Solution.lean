module

public import BinaryRoots.Signs

public section

open Matrix Module BinaryRoots

namespace BinaryRootsChallenge

section

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y B : Matrix V V ℝ} {n : ℕ}

theorem probe_action (hn : n ≠ 0) (hX : Binary X) (hB : X ^ n = B)
    {v : V → ℝ} {r : ℝ} (hv : Probe B n v r) : X *ᵥ v = r • v := by
  exact BinaryRoots.probe_action hn hX hB hv

theorem power_unique (hn : n ≠ 0) (hX : Binary X) (hY : Binary Y)
    (hx : X ^ n = B) (hy : Y ^ n = B)
    (hs : ∀ i x y, Hits B n i x → Hits B n i y → x = y) : X = Y := by
  exact BinaryRoots.power_unique hn hX hY hx hy hs

end

section

variable {V : Type*} [Fintype V] {X B : Matrix V V ℝ}

theorem excess_nonnegative (hX : Binary X) (hx : X * X = B) : 0 ≤ excess B := by
  exact BinaryRoots.excess_nonnegative hX hx

theorem tight_square (X B : Matrix V V ℝ) :
    (Binary X ∧ X * X = B ∧ excess B = 0) ↔
    ∃ S N, Binary S ∧ Sᵀ = S ∧ S * S = B ∧ Fringe B N ∧ X = S + N := by
  exact BinaryRoots.tight_square X B

theorem unique_split {S N T M : Matrix V V ℝ}
    (hS : Binary S) (hs : Sᵀ = S) (ha : S * S = B) (hn : Fringe B N)
    (hT : Binary T) (ht : Tᵀ = T) (hb : T * T = B) (hm : Fringe B M)
    (he : S + N = T + M) : S = T ∧ N = M := by
  exact BinaryRoots.unique_split hS hs ha hn hT ht hb hm he

theorem forced_symmetry (hX : Binary X) (hx : X * X = B)
    (hg : excess B = 0) (hf : FewZeros B) : Xᵀ = X := by
  exact BinaryRoots.forced_symmetry hX hx hg hf

theorem uniqueness_reduction (hX : Binary X) (hx : X * X = B) (hg : excess B = 0) :
    (∀ Y, Binary Y → Y * Y = B → Y = X) ↔
    FewZeros B ∧ ∀ Y Z, Binary Y → Binary Z → Yᵀ = Y → Zᵀ = Z →
      Y * Y = B → Z * Z = B → Y = Z := by
  exact BinaryRoots.uniqueness_reduction hX hx hg

end

section

variable {V : Type*} [Fintype V] {X Y B D : Matrix V V ℝ}

theorem root_constraints (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) : Constraints B (X - Y) := by
  exact BinaryRoots.root_constraints hX hY hx hy hg hf

theorem count_roots (hg : excess B = 0) (hf : FewZeros B)
    {F : Finset (V × V)} (hF : Detects B F) :
    Nat.card {X : Matrix V V ℝ // Binary X ∧ X * X = B} ≤ 2 ^ F.card := by
  exact BinaryRoots.count_roots hg hf hF

variable [DecidableEq V]

theorem constraints_range (hd : Constraints B D) (v : V → ℝ) :
    Residual B (D *ᵥ v) := by
  exact BinaryRoots.constraints_range hd v

end

section

variable {V : Type*} [Fintype V] {B : Matrix V V ℝ}

theorem dimension_bound (hg : excess B = 0) (hf : FewZeros B) :
    Nat.card {X : Matrix V V ℝ // Binary X ∧ X * X = B} ≤
      2 ^ finrank ℝ (Submodule.span ℝ {D | Constraints B D}) := by
  exact BinaryRoots.dimension_bound hg hf

variable [DecidableEq V]

theorem defect_bound (hg : excess B = 0) (hf : FewZeros B) :
    Nat.card {X : Matrix V V ℝ // Binary X ∧ X * X = B} ≤
      2 ^ (finrank ℝ (Submodule.span ℝ {v | Residual B v})).choose 2 := by
  exact BinaryRoots.defect_bound hg hf

end

section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {X Y B D : Matrix V V ℝ} {U : Matrix V I ℝ}

theorem recover_difference (hd : Constraints B D) (hU : Frame B U) :
    U * (Uᵀ * D * U) * Uᵀ = D := by
  exact BinaryRoots.recover_difference hd hU

theorem diagonal_test (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) (hU : Frame B U)
    (ht : ∀ H : Matrix I I ℝ, Hᵀ = H → (∀ i, (U * H * Uᵀ) i i = 0) → H = 0) :
    X = Y := by
  exact BinaryRoots.diagonal_test hX hY hx hy hg hf hU ht

theorem residual_line (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) {u : Matrix V (Fin 1) ℝ} (hu : Frame B u) :
    X = Y := by
  exact BinaryRoots.residual_line hX hY hx hy hg hf hu

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {X Y B : Matrix V V ℝ} {U : Matrix V (Fin 2) ℝ}

theorem plane_test (hX : Binary X) (hY : Binary Y) (hs : Xᵀ = X)
    (ht : Yᵀ = Y) (hx : X * X = B) (hd : Constraints B (X - Y)) (hU : Frame B U) :
    Y * Y = B ↔ Y = X ∨ (Uᵀ * X * U).trace = 0 := by
  exact BinaryRoots.plane_test hX hY hs ht hx hd hU

theorem residual_plane (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) (hU : Frame B U)
    (hT : ∀ r : ℝ, Uᵀ * B * U ≠ r • (1 : Matrix _ _ ℝ)) : X = Y := by
  exact BinaryRoots.residual_plane hX hY hx hy hg hf hU hT

end

section

variable {I : Type*} [Fintype I] [DecidableEq I] {a : I → ℝ}

theorem spectral_test {V : Type*} [Fintype V] [DecidableEq V]
    {X Y B : Matrix V V ℝ} (hX : Binary X) (hY : Binary Y)
    (hx : X * X = B) (hy : Y * Y = B) (hg : excess B = 0) (hf : FewZeros B)
    {U : Matrix V I ℝ} (hU : Frame B U)
    (ha : Uᵀ * B * U = diagonal a) (hi : Function.Injective a)
    {t : ℝ} (htr : (Uᵀ * X * U).trace = t)
    (ht : ∀ x y : I → ℝ, (∀ i, x i ^ 2 = a i) → (∀ i, y i ^ 2 = a i) →
      (∑ i, x i) = t → (∑ i, y i) = t → x = y) : X = Y := by
  exact BinaryRoots.spectral_test hX hY hx hy hg hf hU ha hi htr ht

end

end BinaryRootsChallenge
