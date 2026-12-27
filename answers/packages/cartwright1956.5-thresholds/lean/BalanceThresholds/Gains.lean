module

public import BalanceThresholds.Witness

@[expose] public section
open Finset

namespace BalanceThresholds

namespace Network

variable {V E G : Type} (N : Network V E G)

variable [Fintype E] [Group G]

theorem satisfies (x : V → G) (e : E) :
    e ∈ N.satisfied x ↔ x (N.src e) * N.gain e = x (N.dst e) := by
  classical
  simp [satisfied]

variable {J S : Finset E} {x y : V → G} {e : E}

omit [Fintype E] [Group G] in
theorem endpoints (he : e ∈ J) : N.Linked J (N.src e) (N.dst e) :=
  .rel _ _ ⟨_, he, rfl, rfl⟩

/-- On every component, two solutions differ by a common left translation.
    See `lem:translate`. -/
theorem translation (hx : J ⊆ N.satisfied x) (hy : J ⊆ N.satisfied y)
    {a b : V} (path : N.Linked J a b) :
    x a * (y a)⁻¹ = x b * (y b)⁻¹ := by
  induction path with
  | rel a b h =>
    obtain ⟨d, hd, rfl, rfl⟩ := h
    rw [← (N.satisfies x d).mp (hx hd), ← (N.satisfies y d).mp (hy hd),
      mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem forced (hx : J ⊆ N.satisfied x) (hy : J ⊆ N.satisfied y)
    (link : N.Linked J (N.src e) (N.dst e)) (he : e ∈ N.satisfied y) :
    e ∈ N.satisfied x := by
  have t := N.translation hx hy link
  rw [← (N.satisfies y e).mp he, mul_inv_rev, ← mul_assoc] at t
  have hh := mul_right_cancel t
  apply (N.satisfies x e).mpr
  rw [hh, inv_mul_cancel_right]

/-- An edge between different components can be fitted by translating one
    component without changing any equation of J. See `lem:join`. -/
theorem can_join [DecidableEq E] (hx : J ⊆ N.satisfied x)
    (sep : ¬ N.Linked J (N.src e) (N.dst e)) : Fits N.satisfied (insert e J) := by
  classical
  let c := x (N.src e) * N.gain e * (x (N.dst e))⁻¹
  let y := fun v => if N.Linked J v (N.dst e) then c * x v else x v
  refine ⟨y, ?_⟩
  intro d hd
  apply (N.satisfies y d).mpr
  rcases mem_insert.mp hd with rfl | hd
  · unfold y
    have refl : N.Linked J (N.dst d) (N.dst d) := .refl _
    simp [sep, refl, c]
  · have edge := N.endpoints hd
    have same : N.Linked J (N.src d) (N.dst e) ↔ N.Linked J (N.dst d) (N.dst e) :=
      ⟨fun a => .trans _ _ _ (.symm _ _ edge) a, fun b => .trans _ _ _ edge b⟩
    have eq := (N.satisfies x d).mp (hx hd)
    unfold y
    rw [same]
    split <;> simp [mul_assoc, eq]

end Network
end BalanceThresholds
