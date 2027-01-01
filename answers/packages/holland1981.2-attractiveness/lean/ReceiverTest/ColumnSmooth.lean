module

public import ReceiverTest.Defs
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

private lemma closed_piece {s : Set ℝ} {F f : ℝ → ℝ} {F' : ℝ → ℝ}
    (hs : IsClosed s) (hf : ∀ z ∈ s, F z = f z)
    (hd : ∀ z ∈ s, HasDerivAt f (F' z) z) (z : ℝ) :
    HasDerivWithinAt F (F' z) s z := by
  by_cases hz : z ∈ s
  · exact (hd z hz).hasDerivWithinAt.congr hf (hf z hz)
  have h₀ : 𝓝[s] z = ⊥ := by
    by_contra h
    have he := mem_closure_iff_nhdsWithin_neBot.mpr (show (𝓝[s] z).NeBot from ⟨h⟩)
    exact hz (hs.closure_subset he)
  rw [hasDerivWithinAt_iff_tendsto_slope' hz,h₀]
  exact tendsto_bot

def clipAt (d z : ℝ) := max (-d/2) (min (d/2) z)
def slopeAt (d z : ℝ) := 2*Real.log ((d+z)/d) - 2*z/d
def bendAt (d z : ℝ) := 2*(1/(d+z)-1/d)
def tangent (d u z : ℝ) := rem d u + slopeAt d u*(z-u) + (1/(d+u)-1/d)*(z-u)^2
def slopeLine (d u z : ℝ) := slopeAt d u + bendAt d u*(z-u)
def extendedSlope (d z : ℝ) := slopeLine d (clipAt d z) z
def extendedBend (d z : ℝ) := bendAt d (clipAt d z)

lemma clipAt_inner {d z : ℝ} (hz : |z| ≤ d/2) : clipAt d z = z := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  unfold clipAt
  rw [min_eq_right h₂,max_eq_right (by linarith)]

lemma extendedRem_inner {d z : ℝ} (hz : |z| ≤ d/2) : extendedRem d z = rem d z := by
  change tangent d (clipAt d z) z = _
  simp [clipAt_inner hz,tangent]

lemma slope_inner {d z : ℝ} (hz : |z| ≤ d/2) : extendedSlope d z = slopeAt d z := by
  simp [extendedSlope,slopeLine,clipAt_inner hz]

private lemma paste {d : ℝ} (hd : 0 < d)
    (f : ℝ → ℝ) (g h : ℝ → ℝ → ℝ)
    (hp : ∀ z, |z| ≤ d/2 → g z z = f z)
    (hf : ∀ z, |z| ≤ d/2 → HasDerivAt f (h z z) z)
    (he : ∀ u z, HasDerivAt (g u) (h u z) z) (z : ℝ) :
    HasDerivAt (fun x => g (clipAt d x) x) (h (clipAt d z) z) z := by
  let F := fun x => g (clipAt d x) x
  let F' := fun x => h (clipAt d x) x
  have hl (x) (hx : x ∈ Set.Iic (-d/2)) : clipAt d x = -d/2 := by
    exact max_eq_left ((min_le_right _ _).trans hx)
  have hr (x) (hx : x ∈ Set.Ici (d/2)) : clipAt d x = d/2 := by
    unfold clipAt
    rw [min_eq_left hx,max_eq_right (by linarith)]
  have hm (x) (hx : x ∈ Set.Icc (-d/2) (d/2)) : |x| ≤ d/2 :=
    abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have h₁ : HasDerivWithinAt F (F' z) (Set.Iic (-d/2)) z :=
    closed_piece (F' := F') (f := g (-d/2)) isClosed_Iic
      (fun x hx => by simp only [F,hl x hx])
      (fun x hx => by rw [show F' x = h (-d/2) x by simp [F',hl x hx]]; exact he _ _) z
  have h₂ : HasDerivWithinAt F (F' z) (Set.Icc (-d/2) (d/2)) z :=
    closed_piece (F' := F') (f := f) isClosed_Icc
      (fun x hx => by simp only [F,clipAt_inner (hm x hx),hp x (hm x hx)])
      (fun x hx => by
        rw [show F' x = h x x by simp [F',clipAt_inner (hm x hx)]]
        exact hf x (hm x hx)) z
  have h₃ : HasDerivWithinAt F (F' z) (Set.Ici (d/2)) z :=
    closed_piece (F' := F') (f := g (d/2)) isClosed_Ici
      (fun x hx => by simp only [F,hr x hx])
      (fun x hx => by rw [show F' x = h (d/2) x by simp [F',hr x hx]]; exact he _ _) z
  have hall : Set.Iic (-d/2) ∪ Set.Icc (-d/2) (d/2) ∪ Set.Ici (d/2) = Set.univ := by
    ext x
    simp only [Set.mem_union,Set.mem_Iic,Set.mem_Icc,Set.mem_Ici,Set.mem_univ,iff_true]
    rcases le_total x (-d/2) with h|h
    · exact Or.inl (Or.inl h)
    rcases le_total x (d/2) with h'|h'
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    · exact Or.inr h'
  have h₄ := (h₁.union h₂).union h₃
  rw [hall,hasDerivWithinAt_univ] at h₄
  exact h₄

private lemma log_deriv {d z : ℝ} (hd : 0 < d) (hz : |z| ≤ d/2) :
    HasDerivAt (fun x => Real.log ((d+x)/d)) (1/(d+z)) z := by
  have hp : 0 < d+z := by linarith [(abs_le.mp hz).1]
  have h : HasDerivAt (fun x => (d+x)/d) (1/d) z :=
    ((hasDerivAt_id' z).const_add d).div_const d
  have he := h.log (div_pos hp hd).ne'
  convert he using 1
  field_simp

private lemma original_deriv {d z : ℝ} (hd : 0 < d) (hz : |z| ≤ d/2) :
    HasDerivAt (rem d) (slopeAt d z) z := by
  have hp : 0 < d+z := by linarith [(abs_le.mp hz).1]
  have h := (hasDerivAt_id' z).const_add d
  have he := ((((h.mul (log_deriv hd hz)).sub h).add_const d).const_mul 2).sub
    (((hasDerivAt_id' z).pow 2).div_const d)
  convert he using 1
  · rfl
  unfold slopeAt
  field_simp
  ring

private lemma slope_deriv {d z : ℝ} (hd : 0 < d) (hz : |z| ≤ d/2) :
    HasDerivAt (slopeAt d) (bendAt d z) z := by
  have he := ((log_deriv hd hz).const_mul 2).sub (((hasDerivAt_id' z).const_mul 2).div_const d)
  convert he using 1
  · rfl
  unfold bendAt
  ring

lemma derivative {d : ℝ} (hd : 0 < d) (z : ℝ) :
    HasDerivAt (extendedRem d) (extendedSlope d z) z := by
  refine paste hd (rem d) (tangent d) (slopeLine d) (by intros; simp [tangent]) ?_ ?_ z
  · intro x hx
    simpa [slopeLine] using original_deriv hd hx
  · intro u x
    have h := (hasDerivAt_id' x).sub_const u
    have he := ((h.const_mul (slopeAt d u)).const_add (rem d u)).add
      ((h.pow 2).const_mul (1/(d+u)-1/d))
    convert he using 1
    · rfl
    unfold slopeLine bendAt
    ring

lemma derivative_two {d : ℝ} (hd : 0 < d) (z : ℝ) :
    HasDerivAt (extendedSlope d) (extendedBend d z) z := by
  refine paste hd (slopeAt d) (slopeLine d) (fun u _ => bendAt d u)
    (by intros; simp [slopeLine]) (fun _ hz => slope_deriv hd hz) ?_ z
  intro u x
  have h := (((hasDerivAt_id' x).sub_const u).const_mul (bendAt d u)).const_add
    (slopeAt d u)
  rw [mul_one] at h
  exact h

end ColumnCenter

end ReceiverTest
