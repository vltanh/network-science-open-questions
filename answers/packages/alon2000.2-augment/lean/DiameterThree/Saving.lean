module

public import DiameterThree.SavingCube
public import DiameterThree.SavingBounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

namespace Saving

lemma graph_estimate {V : Type} [Fintype V] {G H : SimpleGraph V} {D : ℕ}
    (hD : 21 ≤ D) (hd : Bounded G D) (hr : Three (G ⊔ H)) {c δ : ℝ}
    (hc : c ≤ 1) (hδ : δ ≤ 1)
    (h : let n : ℝ := Fintype.card V
         let t : ℝ := n - moore D
         n * (t + c * Real.sqrt D) ≤
           2 * (#H.edgeFinset : ℝ) * ((1+δ)*(D:ℝ)^2 + (D+1:ℝ)*max t 0)) :
    (Fintype.card V:ℝ) + c * Real.sqrt D ≤ #H.edgeFinset + (moore D:ℝ) := by
  have hd' : (21:ℝ) ≤ D := by exact_mod_cast hD
  have hv := volume_cast D (by omega)
  dsimp only at h
  by_cases ht : (Fintype.card V:ℝ) - moore D ≤ Real.sqrt D
  · rw [hv] at h ht ⊢
    exact near hd' (Nat.cast_nonneg _) hδ hc ht h
  have hn : moore D ≤ Fintype.card V := by
    have hh := sub_nonneg.mp ((Real.sqrt_nonneg _).trans (le_of_not_ge ht))
    exact_mod_cast hh
  have he := excessBound V G H D (by omega) hd hr
  dsimp only at he
  have he' := (Nat.cast_le (α := ℝ)).mpr he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hn,
    Nat.cast_sub (mooreBound V G H D (by omega) hd hr)] at he'
  rw [hv] at ht he' ⊢
  exact far hd' hc (le_of_not_ge ht) he'

lemma optimum {D n : ℕ} {a : ℝ} (h₀ : a ≤ moore D)
    (hw : ∀ b, Witness n D b → (n:ℝ) + a ≤ b + (moore D:ℝ)) :
    (savings Witness n D : ℝ) + a ≤ moore D := by
  let S := {s : ℕ | ∃ b, b + s ≤ n ∧ Witness n D b}
  change (sSup S:ℕ) + a ≤ (moore D:ℝ)
  by_cases hs : S.Nonempty
  · have hb : BddAbove S := ⟨n,by rintro s ⟨b,h,_⟩; omega⟩
    obtain ⟨b,he,h⟩ := Nat.sSup_mem hs hb
    have h' : (b:ℝ) + sSup S ≤ n := by exact_mod_cast he
    linarith only [h',hw b h]
  rw [Set.not_nonempty_iff_eq_empty.mp hs]
  simpa using h₀

variable (hRobust : ∀ ε : ℝ, 0 < ε →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
      Bounded G D → Three (G ⊔ H) →
      let n : ℝ := Fintype.card V
      let t : ℝ := n - moore D
      n * (t + (1 / Real.sqrt 8 - ε) * Real.sqrt D) ≤
        2 * (#H.edgeFinset : ℝ) * ((1+ε)*(D:ℝ)^2 + (D+1:ℝ)*max t 0))

include hRobust

/-- The saving has a uniform deficit of order at least the square root of the degree. -/
theorem savingDefect (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ n : ℕ,
      (savings Witness n D : ℝ) + (1 / Real.sqrt 8 - ε) * Real.sqrt D ≤ moore D := by
  let δ := min ε 1
  have hp : 0 < δ := lt_min hε zero_lt_one
  have hc : 1 / Real.sqrt 8 - δ ≤ 1 := (sub_le_self _ hp.le).trans constant_le_one
  obtain ⟨D₀,h⟩ := hRobust δ hp
  refine ⟨max D₀ 21,fun D hD n => ?_⟩
  have h21 : 21 ≤ D := by omega
  have hd' : (21:ℝ) ≤ D := by exact_mod_cast h21
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_left ε 1) _) (Real.sqrt_nonneg _))) ?_
  refine optimum ?_ ?_
  · rw [volume_cast D (by omega)]
    exact gap_le_volume hd' hc
  rintro b ⟨V,I,G,H,rfl,hg,_,hb,hr⟩
  exact (graph_estimate h21 hg hr hc (min_le_right ε 1) (h D (by omega) V G H hg hr)).trans
    (add_le_add (Nat.cast_le.mpr hb) le_rfl)

/-- At Moore order the number of added edges grows at least as D to the power 3/2. -/
theorem mooreCost (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
      Fintype.card V = moore D → Bounded G D → Three (G ⊔ H) →
      (1 / (2 * Real.sqrt 8) - ε) * D * Real.sqrt D ≤ (#H.edgeFinset : ℝ) := by
  obtain ⟨D₀,h⟩ := hRobust (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
  refine ⟨max D₀ (max K 21),fun D hD V I G H hn hg hr => ?_⟩
  have h21 : (21:ℝ) ≤ D := by exact_mod_cast (by omega : 21 ≤ D)
  have ht : 1 ≤ ε*D := by
    have h' := hK.le.trans (show (K:ℝ) ≤ D from Nat.cast_le.mpr (by omega))
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp h'
  have h' := h D (by omega) V G H hg hr
  simp only [hn,sub_self,max_self,zero_add,mul_zero,add_zero,volume_cast D (by omega)] at h'
  exact cost hε h21 ht (Nat.cast_nonneg _) h'

end Saving

end DiameterThree
