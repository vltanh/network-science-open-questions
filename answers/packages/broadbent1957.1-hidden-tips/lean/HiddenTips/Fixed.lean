module

public import HiddenTips.Defs

public section

namespace HiddenTips

private theorem local_half (d e : Bool) (k : ℕ) :
    localMiss (1/2) d k = localMiss (1/2) e k := by
  match k with
  | 0 | 1 | _+3 => rfl
  | 2 => cases d <;> cases e <;> decide +kernel

private theorem ray_half (c : ℤ → Bool) (k : ℕ) (r t s : ℤ) :
    rayMiss (1/2) c s k r = rayMiss (1/2) c s k t := by
  induction k generalizing r t with
  | zero => rfl
  | succ k ih =>
    rw [rayMiss, rayMiss, local_half (c r) (c t), ih (r+s) (t+s)]

theorem half (c : ℤ → Bool) (r t : ℤ) (hr : c r = true) (ht : c t = false) :
    (∀ k, treeMiss (1/2) c r k = treeMiss (1/2) c t k) ∧
    secondLayer (c r) = secondLayer (c t) + 1 := by
  constructor
  · rintro (_ | k)
    · rfl
    · rw [treeMiss, treeMiss, local_half (c r) (c t),
        ray_half c k (r-1) (t-1), ray_half c k (r+1) (t+1)]
  · rw [hr, ht]
    rfl

end HiddenTips
