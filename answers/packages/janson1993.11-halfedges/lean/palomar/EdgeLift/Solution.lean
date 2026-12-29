module

public import EdgeLift.Exposed

public section
open PowerSeries
open scoped PowerSeries
open EdgeLift
open scoped Classical

namespace EdgeLiftChallenge

theorem insertSlot (v n : ℕ) :
    slots (v+1) (n+1) = (v+1 : ℝ) * slots (v+1) n +
      n * (n - 1 : ℝ) / 2 * slots v (n-2) := by
  exact EdgeLift.insertSlot v n

theorem normalize (v d : ℕ) :
    slots v (3*v+d) =
      ((3*v+d).factorial : ℝ) * polyVal v d / (6^v * 4^d * (v.factorial : ℝ)) := by
  exact EdgeLift.normalize v d

theorem halfStep (v d : ℕ) :
    (3 * (v+1) + (d+1) : ℝ) * polyVal (v+1) (d+1) =
      (v+1 : ℝ) * (3 * polyVal v (d+1) + 4 * polyVal (v+1) d) := by
  exact EdgeLift.halfStep v d

theorem shifted (v h n : ℕ) :
    (half^[h] (lift v)) n = slots v (n+h) / weight n := by
  exact EdgeLift.shifted v h n

theorem equation (v n : ℕ) :
    half (lift (v+1)) n = (v+1 : ℝ) * lift (v+1) n + raiseTerm (lift v) n := by
  exact EdgeLift.equation v n

theorem uniqueLift (f : ℕ → ℕ → ℝ) (h0 : f 0 = lift 0)
    (hc : ∀ v, f (v+1) 0 = 0)
    (he : ∀ v n, half (f (v+1)) n = (v+1 : ℝ) * f (v+1) n + raiseTerm (f v) n) :
    f = lift := by
  exact EdgeLift.uniqueLift f h0 hc he

theorem square (v n : ℕ) :
    lift v 1 = 0 ∧ half (half (lift v)) n = (n / 2 + 1 : ℝ) * lift v (n+2) := by
  exact EdgeLift.square v n

theorem exposed (v m h : ℕ) :
    (half^[h] (lift v)) (2*m) / 2^m = opened v m h := by
  exact EdgeLift.exposed v m h

theorem endpoint (v m h : ℕ) :
    opened (v+1) m (h+1) = (v+1 : ℝ) * opened (v+1) m h +
      (if m = 0 then 0 else (m + h - 1/2 : ℝ) * opened v (m-1) h) +
      h * (h - 1 : ℝ) / 2 * opened v m (h-2) := by
  exact EdgeLift.endpoint v m h

theorem splice (v m h : ℕ) :
    opened v m (h+2) = 2 * (m+1 : ℝ) * opened v (m+1) h := by
  exact EdgeLift.splice v m h

end EdgeLiftChallenge
