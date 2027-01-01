module

public import ReceiverTest.RareChar

@[expose] public section

namespace ReceiverTest

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

open Rare

theorem collisionAlong (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (a : ℝ) (ha : 0 ≤ a)
    (hN : Tendsto (fun i => k i * degree x (k i)) atTop atTop)
    (hh : Tendsto (fun i => k i * degree x (k i)^2) atTop (𝓝 a)) :
    Tendsto (fun i => (⟨(P (k i)).map (fun ω => pluginDiff ω.1), inferInstance⟩ :
      ProbabilityMeasure ℝ)) atTop
      (@nhds (ProbabilityMeasure ℝ) _
        (⟨(poissonMeasure (a/2).toNNReal).map (collisionShift a), inferInstance⟩ :
          ProbabilityMeasure ℝ)) := by
  obtain ⟨R,hp,hr⟩ := poissonCoupling x b hc
  exact graph_transfer hl hr k (fun _ ω => collisionShift a (doubleCount ω.2))
    ⟨(poissonMeasure (a/2).toNNReal).map (collisionShift a),inferInstance⟩
    (collision_close hc hr hk hN hh) (collision_char hc hr hk ha hh)

/-- The law of the fitted difference at bounded collision intensity. See `ext:collision`. -/
theorem collisionLaw (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (a : ℝ) (ha : 0 ≤ a)
    (hN : Tendsto (fun n : ℕ => n * degree x n) atTop atTop)
    (hh : Tendsto (fun n : ℕ => n * degree x n ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n => (⟨(P n).map (fun ω => pluginDiff ω.1), inferInstance⟩ :
      ProbabilityMeasure ℝ)) atTop
      (@nhds (ProbabilityMeasure ℝ) _ (⟨(poissonMeasure (a/2).toNNReal).map (collisionShift a), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  exact collisionAlong x b P hc hl id tendsto_id a ha hN hh

end

end ReceiverTest
