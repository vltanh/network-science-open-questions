module

public import SparseColours.StoppedDefs
public import SparseColours.RelativeMass

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ) (W : Graph V → ℝ)

def feasibleGain (x : Graph V) := avg fun e => if opt q (e ::ₘ x) ≤ r then W (e ::ₘ x) - W x else 0

lemma past_gain {x : Graph V} (h : r < opt q x) (m : ℕ) :
    draws (feasibleGain q r W) m x = 0 := by
  induction m generalizing x with
  | zero =>
    have he (e : Pair V) : ¬ opt q (e ::ₘ x) ≤ r :=
      not_le.mpr (h.trans_le (opt_mono q (Multiset.le_cons_self x e)))
    simp [draws,feasibleGain,he,avg]
  | succ m ih =>
    have he (e : Pair V) := ih (x:=e ::ₘ x) (h.trans_le (opt_mono q (Multiset.le_cons_self x e)))
    simp [draws,he,avg]

lemma stop_prepend {L : ℕ} (x : Graph V) (e : Pair V) (ω : Fin L → Pair V) :
    lastSuccess q r x ((Fin.consEquiv (fun _ : Fin (L+1) => Pair V)) (e,ω)) =
      if opt q (e ::ₘ x) ≤ r then lastSuccess q r (e ::ₘ x) ω else x := by
  change lastSuccess q r x (Fin.cons (α := fun _ => Pair V) e ω) = _
  rw [lastSuccess]
  simp

lemma stop_mean [Nonempty (Pair V)] (L : ℕ) (x : Graph V) :
    avg (fun ω : Fin L → Pair V => W (lastSuccess q r x ω)) =
      W x + ∑ m ∈ range L, draws (feasibleGain q r W) m x := by
  induction L generalizing x with
  | zero => simp [lastSuccess,avg_const]
  | succ L ih =>
    rw [avg_prepend,sum_range_succ']
    have hs (e : Pair V) :
        avg (fun ω : Fin L → Pair V =>
          W (lastSuccess q r x ((Fin.consEquiv (fun _ : Fin (L+1) => Pair V)) (e,ω)))) =
        W x + ((∑ m ∈ range L, draws (feasibleGain q r W) m (e ::ₘ x)) +
         if opt q (e ::ₘ x) ≤ r then W (e ::ₘ x) - W x else 0) := by
      by_cases he : opt q (e ::ₘ x) ≤ r
      · simp only [stop_prepend,he,ite_true,ih]
        ring
      simp only [stop_prepend,he,ite_false,avg_const,past_gain q r W (lt_of_not_ge he)]
      simp
    simp only [hs,avg_add,avg_const,avg_sum]
    rfl

theorem stopped_weight (Γ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V], 2 ≤ Fintype.card V →
      ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ r L : ℕ, L ≤ Γ * Fintype.card V →
      ∀ W : Multiset (Pair V) → ℝ, Monotone W → 0 ≤ W 0 →
      avg (fun ω : Fin L → Pair V => total (fun x => activity q r x * W x) 0 ω) ≤
        K * avg (fun ω : Fin L → Pair V => W (lastSuccess q r 0 ω)) := by
  obtain ⟨K,hK,h⟩ := increasing_occupation Γ
  refine ⟨K,hK,?_⟩
  intro V _ hn q _ hq r L hL W hw h₀
  have := pair_nonempty hn
  rw [mean_total,stop_mean]
  exact h hn q hq r L hL W hw h₀

end SparseColours.Occ
