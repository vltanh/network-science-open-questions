module

public import CliqueSubdivisions.ArrivalLower

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {m n : ℕ} {D : Fin (m+1) → ℕ} {t : Fin (m+1) → ℝ}
  {Ω : Type} [Fintype Ω] {w : ℕ → Ω → ℝ} {cut : Fin (m+1) → Ω → Prop}
  {j i : Fin (m+1)}

lemma prob_parts {V : Type} [Fintype V] (v : V → ℝ) (P E : V → Prop) :
    prob v (fun x => P x ∧ E x) + prob v (fun x => P x ∧ ¬ E x) = prob v P := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : E x <;> simp [he]

lemma split_defect (h : Schedule D t) (hj : Last D j) (b : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) (n : ℕ) :
    defect D t w cut j b E n + defect D t w cut j b (fun z => ¬E z) n =
      (b+1:ℝ) * observe D w cut n (fun z => z j = b+1) -
        intensity (D j) (t j) * observe D w cut n (fun z => z j = b) := by
  unfold defect prior observe
  rw [sub_add_sub_comm,← mul_add,← sum_add_distrib,← h.sum_rate hj,sum_mul]
  congr 1
  · exact congrArg ((b+1:ℝ) * ·) (prob_parts _ _ _)
  apply sum_congr rfl
  intro k _
  rw [← mul_add]
  exact congrArg (increments D t k * ·) (prob_parts _ _ _)

namespace Experiment

variable (h : Experiment D t w cut)
include h

lemma atom (j : Fin (m+1)) (b : ℕ) :
    Tendsto (fun n => observe D w cut n (fun z => z j = b))
      atTop (𝓝 (poissonAtom (intensity (D j) (t j)) b)) := by
  have hv := (h.tails j b).sub (h.tails j (b+1))
  have he (a) : tail a b - tail a (b+1) = poissonAtom a b := by
    unfold tail poissonAtom
    rw [sum_range_succ]
    ring
  rw [he] at hv
  apply hv.congr'
  filter_upwards with n
  unfold observe prob
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> first | omega | simp_all

lemma recurrence : Recurrence D (increments D t) (fun n => tagWeight (w n))
    (fun n (x : Tags Ω n) => counts D (seen cut x)) := by
  intro j hj b E
  change Tendsto (defect D t w cut j b E) atTop (𝓝 0)
  have he := ((h.atom j (b+1)).const_mul (b+1:ℝ)).sub
    ((h.atom j b).const_mul (intensity (D j) (t j)))
  rw [mul_comm (b+1:ℝ), Histogram.atom_step,mul_comm (intensity _ _),sub_self] at he
  have hs := he.comp (tendsto_add_atTop_nat 1)
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_order.mpr ⟨h.lower hj b E,?_⟩
  intro ε hε
  filter_upwards [h.lower hj b (fun z => ¬ E z) (-ε/2) (by linarith),
    hs.eventually_lt_const (show (0:ℝ) < ε/2 by linarith)] with n hn hh
  have hx := split_defect (w := w) (cut := cut) h.toSchedule hj b E (n+1)
  simp only [Function.comp_apply] at hh
  linarith only [hx,hh,hn]

theorem law (E : (Fin (m+1) → ℕ) → Prop) :
    Tendsto (fun n => observe D w cut n E) atTop (𝓝 (arrivalMass D (increments D t) E)) := by
  refine recurrence_limit _ _ _ _ h.order h.toSchedule.nonneg
    (fun n => h.nonneg n) (fun n => tag_sum _ _ (h.mass n)) ?_ ?_ h.recurrence E
  · intro n x i j hij hd
    unfold counts
    rw [hd]
    exact supply_mono (host_mono (h.monotone x hij)) _
  intro j hj b
  rw [h.toSchedule.sum_rate hj]
  exact h.tails j b

end Experiment

end Arrival
end CliqueSubdivisions
