module

public import ReceiverTest.ProfileUpper

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Margins

variable {n : ℕ} (A : Digraph n)

def fullSup :=
  sSup (Set.range (fun w : (Fin n → ℝ) × (Fin n → ℝ) × ℝ =>
      fitLog A w.1 w.2.1 w.2.2))
def senderSup := sSup (Set.range (fun w : (Fin n → ℝ) × ℝ => fitLog A w.1 0 w.2))

lemma sender_bound (u : Fin n → ℝ) (ρ : ℝ) : fitLog A u 0 ρ ≤ senderSup A :=
  le_csSup ⟨0,Set.forall_mem_range.mpr fun w => fitLog_nonpos A w.1 0 w.2⟩
    ⟨(u,ρ),rfl⟩

lemma full_bound (u v : Fin n → ℝ) (ρ : ℝ) : fitLog A u v ρ ≤ fullSup A :=
  le_csSup ⟨0,Set.forall_mem_range.mpr fun w => fitLog_nonpos A w.1 w.2.1 w.2.2⟩
    ⟨(u,v,ρ),rfl⟩

private lemma lower_log {a b ε : ℝ} (ha : 0 ≤ a)
    (h : 0 < a → 0 < b) (he : 0 < ε) : a*Real.log b ≤ a*Real.log (b+ε) := by
  rcases ha.eq_or_lt with h'|h'
  · simp [← h']
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (h h') (by linarith)) ha

private lemma lower_objective (r t : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) :
    objective (out A) (incoming A) r t ≤
      fitLog A (fun i => Real.log (r i)) (fun i => Real.log (t i)) 0 := by
  unfold fitLog
  simp only [Real.exp_log (hr _),Real.exp_log (ht _),Real.exp_zero]
  exact (compareFit _ _ _ _ _ 1).2 (fun i => (hr i).le) (fun i => (ht i).le)

lemma lower_full (r t : Fin n → ℝ)
    (hr : available (out A) r) (ht : available (incoming A) t) :
    objective (out A) (incoming A) r t ≤ fullSup A := by
  let F := fun ε : ℝ => (∑ i, out A i * Real.log (r i)) +
    (∑ i, incoming A i * Real.log (t i)) -
      (∑ i, (r i+ε))*(∑ j, (t j+ε))
  have hF : Continuous F := by unfold F; fun_prop
  have h₀ : F 0 = objective (out A) (incoming A) r t := by simp [F,objective]
  rw [← h₀]
  refine le_of_tendsto (hF.continuousWithinAt (x := 0) (s := Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hr' (i) : 0 < r i + ε := add_pos_of_nonneg_of_pos (hr i).1 he
  have ht' (i) : 0 < t i + ε := add_pos_of_nonneg_of_pos (ht i).1 he
  refine le_trans ?_ ((lower_objective A _ _ hr' ht').trans (full_bound A _ _ _))
  refine sub_le_sub ?_ le_rfl
  exact add_le_add (sum_le_sum fun i _ =>
    lower_log (out_nonneg A i) (hr i).2 he)
    (sum_le_sum fun i _ => lower_log (in_nonneg A i) (ht i).2 he)

lemma lower_sender (r : Fin n → ℝ) (hr : available (out A) r) :
    objective (out A) (incoming A) r (fun _ => 1) ≤ senderSup A := by
  let F := fun ε : ℝ => (∑ i, out A i * Real.log (r i)) +
    (∑ i, incoming A i * Real.log 1) -
      (∑ i, (r i+ε))*(∑ _j : Fin n, (1:ℝ))
  have hF : Continuous F := by unfold F; fun_prop
  have h₀ : F 0 = objective (out A) (incoming A) r (fun _ => 1) := by simp [F,objective]
  rw [← h₀]
  refine le_of_tendsto (hF.continuousWithinAt (x := 0) (s := Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hr' (i) : 0 < r i + ε := add_pos_of_nonneg_of_pos (hr i).1 he
  have h := lower_objective A _ (fun _ => 1) hr' (fun _ => zero_lt_one)
  simp only [Real.log_one] at h
  refine le_trans ?_ (h.trans (sender_bound A _ _))
  refine sub_le_sub ?_ le_rfl
  exact add_le_add (sum_le_sum fun i _ =>
    lower_log (out_nonneg A i) (hr i).2 he) le_rfl

end Margins

end ReceiverTest
