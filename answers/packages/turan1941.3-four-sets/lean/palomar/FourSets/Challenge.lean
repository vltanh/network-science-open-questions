module

public import FourSets.Defs

public section

open Finset FourSets

namespace FourSetsChallenge

/-- The complement relation for finite Turán systems. -/
theorem transversal_iff {V : Pts} {E : Fam} {k : ℕ} (h : Uniform V E)
    (hk : k ≤ #V) : Turan V E k ↔ Large E (#V - k + 1) := by sorry

/-- The upper bound from the complete five-point and Fano blocks. -/
theorem upper {m : ℕ} {V : Pts} (hm : 0 < m) (hv : #V = 7*m+3) :
    ∃ E, Uniform V E ∧ Turan V E (4*m+3) ∧ #E = 7*m+3 := by sorry

/-- Lemma 2. Vertices of degree below three in a tight subcubic family. -/
theorem equality_piece (hy : HenningYeo) {V : Pts} {E : Fam}
    (hu : Uniform V E) (hd : Subcubic V E)
    (heq : ∀ T, Covers T E → 3 * #V + 2 * #E ≤ 12 * #T)
    {z : ℕ} (hz : z ∈ V) (hdz : #(star E z) ≤ 2) :
    ∃ C : Tri, z ∈ C.base ∧ Piece V E C.base C.edges := by sorry

/-- Lemma 3. Any ordering may put a triple meeting D first. -/
theorem requests {V D A B C F : Pts} {E : Fam} {t : ℕ}
    (h : Tiles V E 0 t) (hd : #D = 3) (hs : Disjoint D V)
    (ha : A ⊆ D ∪ V) (hb : B ⊆ D ∪ V) (hc : C ⊆ D ∪ V) (hf : F ⊆ D ∪ V)
    (na : #A = 3) (nb : #B = 3) (nc : #C = 3) (nf : #F = 3)
    (had : Meets A D) :
    ∃ T d, Covers T E ∧ #T ≤ t ∧ T ⊆ V ∧ d ∈ D ∧ Meets (insert d T) A ∧
      Meets (insert d T) B ∧ Meets (insert d T) C ∧ Meets (insert d T) F := by sorry

/-- The four-uniform bound of Chvátal and McDiarmid. -/
theorem chvatal_mcdiarmid : ChvatalMcDiarmid := by sorry

/-- The equality characterization of Henning and Löwenstein. -/
theorem henning_lowenstein : HenningLowenstein := by sorry

/-- The lower bound from the mixed-edge theorem of Henning and Yeo. -/
theorem lower (hy : HenningYeo)
    {m : ℕ} {V : Pts} {E : Fam} (hm : 0 < m) (hv : #V = 7*m+3)
    (hu : Uniform V E) (ht : Turan V E (4*m+3)) : 7*m+3 ≤ #E := by sorry

/-- Theorem 1. The finite minimum on every ground set of the indicated size. -/
theorem exact_value (hy : HenningYeo)
    {m : ℕ} {V : Pts} (hm : 0 < m) (hv : #V = 7*m+3) : Exact m V := by sorry

end FourSetsChallenge
