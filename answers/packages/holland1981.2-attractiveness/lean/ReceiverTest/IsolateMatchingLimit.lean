module

public import ReceiverTest.IsolateEmpty

@[expose] public section

namespace ReceiverTest

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

open Isolate

lemma Isolate.matching_estimate {k n : ℕ} {A : Digraph n} (h : Match A k)
    (hn : 2*((k:ℝ)+1) ≤ (n:ℝ)) :
    |pluginDiff A - matchingShift k| ≤ (4*(k:ℝ)*(k+1)+2*(k:ℝ)^2)/n := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have hz : arcCount A = 0 := by simpa using h.total
    simp [pluginDiff,matchingShift,sampleDegree,hz,emptyGain A hz,phi_zero]
  have hp : 0 < (n:ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have hk' : 0 < (k:ℝ) := by positivity
  have hf := h.full_exact (by exact_mod_cast hk)
  have hs := h.sender_estimate hn
  have hm := mean_estimate hk' hp
  rw [pluginDiff,matchingShift,sampleDegree,h.total]
  change |2*(fullSup A-senderSup A)-_ - _| ≤ _
  rw [hf,value,abs_le,add_div]
  rw [Real.log_div hk'.ne' hp.ne'] at hm
  have h₄ : 4*(k:ℝ)*(k+1)/n = 2*(2*k*(k+1)/n) := by ring
  rw [h₄]
  constructor <;> linarith [hm.1,hm.2,hs.1,hs.2]

/-- Lemma `lem:matching`. A matching of fixed size has a uniform limiting shift. -/
theorem matchingLimit (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Digraph n, arcCount A = k → incidenceExcess A = 0 →
      |pluginDiff A - matchingShift k| ≤ ε := by
  let B := 4*(k:ℝ)*(k+1)+2*(k:ℝ)^2
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2*((k:ℝ)+1))),
    ht.eventually (eventually_ge_atTop (B/ε))] with n hn hb
  intro A hA he
  have hp : 0 < (n:ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) k)]
  refine le_trans (matching_estimate ⟨hA,he⟩ hn) ?_
  exact (div_le_iff₀ hp).mpr (by rw [mul_comm ε]; exact (div_le_iff₀ hε).mp hb)

end

end ReceiverTest
