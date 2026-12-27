module

public import TreeCounts.Pairs

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TreeCounts.Pairs

variable {V : Type*} [Fintype V] [DecidableEq V] {A B C G : Matrix V V ℝ} {p : V → ℝ} {d : V → ℕ}

lemma edge_sum (ha : A.IsHermitian) (hd : ∀ i, A i i = 0) (S : Finset V) :
    (∑ e ∈ (graph V).cut S, restrict A e) = ∑ i ∈ S, ∑ j ∈ Sᶜ, A i j := by
  have ht := all (fun i j => if i ∈ S then if j ∉ S then A i j else 0 else 0) (by simp [hd])
  have hs (i : V) : ∑ j, (if i ∈ S then if j ∉ S then A i j else 0 else 0) =
      if i ∈ S then ∑ j ∈ Sᶜ, A i j else 0 := by
    have hS : Sᶜ = univ.filter fun j => j ∉ S := by ext; simp
    by_cases hi : i ∈ S <;> simp [hi,hS,sum_filter]
  simp only [hs,sum_ite_mem,univ_inter] at ht
  rw [ht,Graph.cut,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [show A e.1.2 e.1.1 = A e.1.1 e.1.2 from ha.apply _ _]
  by_cases hl : e.1.1 ∈ S <;> by_cases hr : e.1.2 ∈ S <;>
    simp [hl,hr,Graph.crosses,graph,restrict]

lemma side_estimate (h : Calibrated p d) {s t : ℝ} {i : V} (hs : p i^2 ≤ s)
    (ht : p i^2 ≤ t) (he : s+t = total p) :
    1 ≤ s*t / total p := by
  have h1 : (1:ℝ) ≤ d i := by exact_mod_cast h.positive i
  rw [← h.prescribed,centre_degree _ _ h.pos] at h1
  refine h1.trans ?_
  have hw := total_pos h.pos i
  field_simp
  rw [← he]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)]

lemma cut (h : Calibrated p d) (S : Finset V) (hs : S.Nonempty) (ht : Sᶜ.Nonempty) :
    1 ≤ ∑ e ∈ (graph V).cut S, restrict (centre p) e := by
  have hf := centre_feasible p
  rw [edge_sum hf.symm hf.loopless]
  have he : (∑ i ∈ S, ∑ j ∈ Sᶜ, centre p i j) =
    (∑ i ∈ S, p i ^ 2) * (∑ j ∈ Sᶜ, p j ^ 2) / total p := by
    rw [sum_mul,sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum,sum_div]
    refine sum_congr rfl fun j hj => ?_
    have hn : i ≠ j := fun e => mem_compl.mp hj (e ▸ hi)
    simp [centre,hn,mul_pow]
  rw [he]
  have hw := sum_add_sum_compl S (fun i => p i ^2)
  rcases le_total (∑ i ∈ S, p i ^ 2) (∑ j ∈ Sᶜ, p j ^ 2) with hl|hl
  · obtain ⟨i,hi⟩ := hs
    have hi' := single_le_sum (f := fun i => p i ^2) (fun _ _ => sq_nonneg _) hi
    exact side_estimate h hi' (hi'.trans hl) hw
  obtain ⟨i,hi⟩ := ht
  have hi' := single_le_sum (f := fun i => p i ^2) (fun _ _ => sq_nonneg _) hi
  exact side_estimate h (hi'.trans hl) hi' hw

lemma target (h : Calibrated p d) : (graph V).Target (restrict (centre p)) d := by
  refine ⟨unequal,fun e => ?_,h.positive,fun v => ?_,h.even,fun S hs hc => cut h S hs ?_⟩
  · simp only [restrict,centre,Matrix.of_apply,ite_eq_right (unequal e)]
    exact div_pos (pow_pos (mul_pos (h.pos _) (h.pos _)) _) (total_pos h.pos e.1.1)
  · have hf := centre_feasible p
    rw [← row hf.symm hf.loopless,h.prescribed]
  obtain ⟨i,hi⟩ := hc
  refine ⟨i,mem_compl.mpr ?_⟩
  let _ : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  exact mem_compl.mp hi

end TreeCounts.Pairs
