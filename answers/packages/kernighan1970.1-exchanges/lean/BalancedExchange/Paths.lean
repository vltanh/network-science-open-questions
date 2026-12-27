module

public import BalancedExchange.Walk

@[expose] public section
open Finset
namespace BalancedExchange

variable {D E : Type} [DecidableEq E] {R A : Finset E} {s t : E → D}
  {w : E → ℝ} {x y : D} {p q : List E} {e : E}

theorem cheapest (ok : Conservative R s t w) (y : D) :
    ∃ d : ℝ, (∃ x p, Route R s t x p y ∧ (p.map w).sum = d) ∧
      ∀ x p, Route R s t x p y → d ≤ (p.map w).sum := by
  classical
  let sets := R.powerset.filter fun A =>
    ∃ x p, Route R s t x p y ∧ p.Nodup ∧ p.toFinset = A
  have mem {x p} (walk : Route R s t x p y) (fresh : p.Nodup) : p.toFinset ∈ sets :=
    mem_filter.mpr ⟨mem_powerset.mpr walk.subset, x, p, walk, fresh, rfl⟩
  have ne : sets.Nonempty :=
    ⟨_, mem (show Route R s t y [] y by rfl) List.nodup_nil⟩
  obtain ⟨A, ha, least⟩ := sets.exists_min_image (fun A => ∑ e ∈ A, w e) ne
  obtain ⟨x, p, walk, fresh, eq⟩ := (mem_filter.mp ha).2
  refine ⟨∑ e ∈ A, w e, ⟨x, p, walk, ?_⟩, fun z q trip => ?_⟩
  · rw [← eq, List.sum_toFinset _ fresh]
  · obtain ⟨r, good, no, le⟩ := trip.prune ok
    have best := least _ (mem good no)
    rw [List.sum_toFinset _ no] at best
    exact best.trans le

/-- A potential exists exactly when no set of arcs of negative weight
    conserves flow at every node. See `lem:paths`. -/
theorem prices_iff : Conservative R s t w ↔
    ∃ φ : D → ℝ, ∀ e ∈ R, φ (t e) - φ (s e) ≤ w e := by
  constructor
  · intro ok
    choose d spec using cheapest ok
    refine ⟨d, fun e mem => ?_⟩
    obtain ⟨x,p,h,eq⟩ := (spec (s e)).1
    have le := (spec (t e)).2 x _ (h.append mem rfl)
    rw [List.map_append, List.sum_append, eq, List.map_singleton, List.sum_singleton] at le
    linarith
  · rintro ⟨φ,h⟩ A sub cycle
    rw [← cycle φ]
    exact sum_le_sum fun e he => h e (sub he)

end BalancedExchange
