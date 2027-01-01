module

public import CliqueSubdivisions.ArrivalCharge

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {m n : ℕ} {D : Fin (m+1) → ℕ} {t : Fin (m+1) → ℝ}
  {Ω : Type} [Fintype Ω] {w : ℕ → Ω → ℝ} {cut : Fin (m+1) → Ω → Prop}
  {j i : Fin (m+1)}

/-- Every strictly negative constant is eventually a lower bound. -/
def Lower (u : ℕ → ℝ) := ∀ c : ℝ, c < 0 → ∀ᶠ n in atTop, c < u n

lemma Lower.sum {ι : Type} (s : Finset ι) (f : ℕ → ι → ℝ)
    (hf : ∀ i ∈ s, Lower (fun n => f n i)) : Lower (fun n => ∑ i ∈ s, f n i) := by
  induction s using Finset.induction_on with
  | empty => exact fun c hc => Eventually.of_forall fun _ => by simpa using hc
  | @insert a s ha ih =>
    intro c hc
    have hx : c/2 < 0 := by linarith
    filter_upwards [hf a (mem_insert_self _ _) _ hx,
      ih (fun i hi => hf i (mem_insert_of_mem hi)) _ hx] with n h₁ h₂
    rw [sum_insert ha]
    linarith

def observe (D : Fin (m+1) → ℕ) (w : ℕ → Ω → ℝ) (cut : Fin (m+1) → Ω → Prop)
    (n : ℕ) (E : (Fin (m+1) → ℕ) → Prop) :=
  prob (tagWeight (w n)) (fun x : Tags Ω n => E (counts D (seen cut x)))

def defect (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (w : ℕ → Ω → ℝ)
    (cut : Fin (m+1) → Ω → Prop) (j : Fin (m+1)) (b : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) (n : ℕ) :=
  (b+1:ℝ) * observe D w cut n (fun z => z j = b+1 ∧ E (truncate D (D j) z)) -
    ∑ i ∈ group D j, increments D t i * observe D w cut n (prior D j b E i)

namespace Experiment

variable (h : Experiment D t w cut)
include h

lemma charge_estimate (hj : Last D j) (hi : i ∈ group D j) (b : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) (δ : ℝ) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      let P := prob (tagWeight (w (n+1)))
        (fun x : Tags Ω n => prior D j b E i (counts D (seen cut x)))
      let B := prob (tagWeight (w (n+1))) (fun x : Tags Ω n =>
        ¬ Regular D t j ε (seen cut x))
      increments D t i * (P - B) - δ ≤ (n+1:ℝ) * charge D j b E w cut n i := by
  obtain ⟨ε,he,hr⟩ := h.track_estimate hj hi δ hd
  refine ⟨ε,he,?_⟩
  filter_upwards [hr] with n hn
  let G (x : Tags Ω n) := prior D j b E i (counts D (seen cut x)) ∧
    Regular D t j ε (seen cut x)
  have hp : prob (tagWeight (w (n+1))) G ≤ 1 :=
    prob_one (h.nonneg _) (tag_sum _ _ (h.mass _)) _
  have hgap := prob_add (A := fun x : Tags Ω n => prior D j b E i (counts D (seen cut x)))
    (B := G) (C := fun x => ¬ Regular D t j ε (seen cut x)) (h.nonneg (n+1))
    (fun _ hr hg hreg => hg ⟨hr,hreg⟩)
  refine le_trans (b := (increments D t i - δ)*prob (tagWeight (w (n+1))) G) ?_ ?_
  · have hv := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hgap)
      (h.toSchedule.nonneg i)
    linarith only [hv,mul_le_of_le_one_right hd.le hp]
  unfold charge prob
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : G x
  · rw [ite_eq_left hx,ite_eq_left hx.1]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (hn x hx.2) (h.nonneg (n+1) x)
      _ = _ := by unfold prob; ring
  rw [ite_eq_right hx,mul_zero]
  refine mul_nonneg (by positivity) (ite_nonneg ?_ le_rfl)
  exact mul_nonneg (h.nonneg _ x) (prob_nonneg (h.star_nonneg _) _)

lemma charge_lower (hj : Last D j) (hi : i ∈ group D j) (b : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) :
    Lower (fun n => (n+1:ℝ) * charge D j b E w cut n i -
      increments D t i * observe D w cut (n+1) (prior D j b E i)) := by
  intro c hc
  obtain ⟨δ,hd,hr⟩ := h.charge_estimate hj hi b E (-c/2) (by linarith)
  have hh := (((h.deletion (prior D j b E i)).sub (h.regular j hd)).const_mul
    (increments D t i)).sub_const (-c/2)
  rw [sub_zero,mul_zero,zero_sub] at hh
  filter_upwards [hr,hh.eventually_const_lt (show c < -(-c/2) by linarith)] with n hn hv
  unfold observe
  linarith only [hn,hv]

lemma lower (hj : Last D j) (b : ℕ) (E : (Fin (m+1) → ℕ) → Prop) :
    Lower (fun n => defect D t w cut j b E (n+1)) := by
  have hs := Lower.sum (group D j)
    (fun n i => (n+1:ℝ) * charge D j b E w cut n i -
      increments D t i * observe D w cut (n+1) (prior D j b E i))
    (fun _ hi => h.charge_lower hj hi b E)
  intro c hc
  filter_upwards [hs c hc] with n hn
  rw [sum_sub_distrib] at hn
  exact hn.trans_le (sub_le_sub_right (h.mark_bound hj b E n) _)

end Experiment

end Arrival
end CliqueSubdivisions
