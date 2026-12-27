module

public import SwitchPaths.Metric

public section
open Finset
open SwitchPaths
open scoped Classical

namespace SwitchPathsChallenge

variable {I X : Type} [Fintype I]

theorem alternatives {R : Side I X → Side I X → Prop} (h : Rules R)
    {a b : Side I X} (e : R a b) :
    a.1 = b.1 ∨ (a.1 = 0 ∧ Batch b.1) ∨ (b.1 = 0 ∧ Batch a.1) := by
  exact SwitchPaths.alternatives h e

theorem coordinates {R : Side I X → Side I X → Prop} (h : Rules R)
    (n : I → ℕ) (v : Stock I X) :
    Adj R (display X n) v ↔ ∃ m, v = display X m ∧ Move n m := by
  exact SwitchPaths.coordinates h n v

theorem ray {R : Side Unit X → Side Unit X → Prop} (h : Rules R)
    (n : ℕ) (v : Stock Unit X) :
    Adj R (display X (fun _ => n)) v ↔
      ∃ m : ℕ, v = display X (fun _ => m) ∧ (n + 1 = m ∨ m + 1 = n) := by
  exact SwitchPaths.ray h n v

theorem lower {n m : I → ℕ} {t : ℕ} (w : Walk Move t n m) :
    cost n m ≤ t := by
  exact SwitchPaths.lower w

theorem layer (d : I → ℕ) (t : ℕ) (pos : d ≠ 0) (cap : load d ≤ t+1) :
    ∃ b r, Batch b ∧ d = b + r ∧ load r ≤ t := by
  exact SwitchPaths.layer d t pos cap

theorem schedule (d : I → ℕ) :
    ∀ n : I → ℕ, Walk Move (load d) n (n + d) := by
  exact SwitchPaths.schedule d

theorem geodesic (n m : I → ℕ) :
    Walk Move (cost n m) n m := by
  exact SwitchPaths.geodesic n m

theorem component {R : Side I X → Side I X → Prop} (h : Rules R)
    (n : I → ℕ) (v : Stock I X) :
    (∃ t, Walk (Adj R) t (display X n) v) ↔ ∃ m, v = display X m := by
  exact SwitchPaths.component h n v

theorem distance {R : Side I X → Side I X → Prop} (h : Rules R)
    (n m : I → ℕ) :
    IsLeast {t : ℕ | Walk (Adj R) t (display X n) (display X m)} (cost n m) := by
  exact SwitchPaths.distance h n m

end SwitchPathsChallenge
