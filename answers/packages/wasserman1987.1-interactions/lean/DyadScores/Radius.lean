module

public import DyadScores.Witness
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DyadScores

variable {V : Type}

/-- Four entry perturbations bound the error of an alternating contrast. See `lem:error`. -/
theorem perturb {V : Type} (Z X : V → V → ℝ) (u : V → ℝ) (r : ℝ)
    (h : ∀ i j, i ≠ j → |Z i j - (X i j + u i + u j)| < r)
    (i j k l : V) (hq : quad i j k l) :
    |alt Z i j k l - alt X i j k l| < 4*r := by
  obtain ⟨_,_,hik,hil,hjk,hjl⟩ := hq
  have h₁ := abs_lt.mp (h i k hik)
  have h₂ := abs_lt.mp (h i l hil)
  have h₃ := abs_lt.mp (h j k hjk)
  have h₄ := abs_lt.mp (h j l hjl)
  unfold alt
  rw [abs_lt]
  constructor <;> linarith

/-- At most one integer lies strictly within a half unit. See `lem:round`. -/
theorem roundUnique (x : ℝ) (m n : ℤ)
    (hm : |x - m| < 1/2) (hn : |x - n| < 1/2) : m = n := by
  have h₁ := abs_lt.mp hm
  have h₂ := abs_lt.mp hn
  have hlo : (m:ℝ) < (n:ℝ) + 1 := by linarith
  have hhi : (n:ℝ) < (m:ℝ) + 1 := by linarith
  have h₃ : m < n + 1 := by exact_mod_cast hlo
  have h₄ : n < m + 1 := by exact_mod_cast hhi
  omega

/-- Without singleton blocks a quarter-unit accuracy recovers the partition. See `thm:recover`. -/
theorem recovery {V : Type} (Z : V → V → ℝ) (B : V → V → Prop)
    (hB : Equivalence B) (hb : ∀ i, ∃ j, i ≠ j ∧ B i j)
    (u : V → ℝ) (h : ∀ i j, i ≠ j → |Z i j - (ideal B i j + u i + u j)| < 1/4) :
    connectedScore Z = B := by
  have herr (i j k l) (hq : quad i j k l) : |alt Z i j k l - alt (ideal B) i j k l| < 1 := by
    simpa using perturb Z (ideal B) u (1/4) h i j k l hq
  funext i j
  apply propext
  constructor
  · intro hc
    by_contra hij
    obtain ⟨k,hik,hi⟩ := hb i
    obtain ⟨l,hjl,hj⟩ := hb j
    have hneq : i ≠ j := fun h => hij (h ▸ hB.refl _)
    have hjk : ¬ B j k := fun h => hij (hB.trans hi (hB.symm h))
    have hil : ¬ B i l := fun h => hij (hB.trans h (hB.symm hj))
    have hq : quad i j k l :=
      ⟨hneq,fun h => hil (h ▸ hi),hik,fun h => hil (h ▸ hB.refl _),
        fun h => hjk (h ▸ hB.refl _),hjl⟩
    have hval : alt (ideal B) i j k l = 2 := by
      norm_num [alt,ideal,hi,hj,hjk,hil]
    have hh := abs_lt.mp (herr _ _ _ _ hq)
    have hu := (abs_le.mp (hc _ _ hq)).2
    linarith
  intro hij k l hq
  have same (x) : ideal B i x = ideal B j x := by
    have hiff : B i x ↔ B j x := ⟨hB.trans (hB.symm hij), hB.trans hij⟩
    simp [ideal,hiff]
  have he : alt (ideal B) i j k l = 0 := by simp [alt,same]
  simpa [he] using (herr _ _ _ _ hq).le

/-- A clique on half the actors gives a small residual. See `lem:half`. -/
theorem halfExample (t : ℝ) (ht : 2 ≤ t) :
    let q := t * (t-1) / (2*t-1)
    residual (2*t) q 0 0 0 = t/(4*t-2) ∧
    residual (2*t) q (t-1) (t-1) 1 = t/(4*t-2) ∧
    residual (2*t) q 0 (t-1) 0 = -(t-1)/(4*t-2) := by
  have h : 0 < 2*t-1 := by linarith
  have h' : 0 < 2*t-2 := by linarith
  have h'' : 0 < 4*t-2 := by linarith
  have h4 : 0 < t-1 := by linarith
  have h5 : 0 < 2*t-1 := by linarith
  have h6 : 0 < t := by linarith
  simp only [residual,show 4*t-2=2*(2*t-1) from by ring,show 2*t-2=2*(t-1) from by ring]
  constructor
  · field_simp;ring
  constructor
  · field_simp;ring
  · field_simp
    have hx := mul_inv_cancel₀ h.ne'
    linear_combination (t-1)*hx

/-- A balanced split with an outside pair gives a second extremal residual. See `lem:split`. -/
theorem splitExample (t : ℝ) (ht : 2 ≤ t) :
    let q := 2*t^2/(2*t+1)
    residual (2*t+2) q t t 0 = -(t+1)/(2*t+1) ∧
    residual (2*t+2) q t t 1 = t/(2*t+1) ∧
    residual (2*t+2) q t 0 0 = -1/(2*(2*t+1)) ∧
    residual (2*t+2) q 0 0 0 = t/(2*t+1) := by
  have h : 0 < t := by linarith
  have h' : 0 < 2*t+1 := by linarith
  simp only [residual,add_sub_cancel_right]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

end DyadScores
