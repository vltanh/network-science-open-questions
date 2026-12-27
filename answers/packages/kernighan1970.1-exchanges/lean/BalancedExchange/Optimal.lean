module

public import BalancedExchange.Tariff

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B]
  {p q : V → B} {L C : Finset (Finset V)} {S T : Finset V} {i j : B} {u v : V}
  {c : Finset V → ℝ} {h : V → B → ℝ} {π : B → ℝ} {τ : Finset V → B → ℝ}

theorem path_line (nn : ∀ S ∈ L, 0 ≤ c S) (cert : Certificate L c h p π τ) (q : V → B) :
    (∑ v, pathPrice L τ v (q v)) - ∑ v, pathPrice L τ v (p v) ≤
      energy L c q - energy L c p := by
  rw [path_total, path_total, energy, energy, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun S hs => ?_
  rw [square, square, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  have le := marginal_line (x := countAt p S i) (y := countAt q S i) (nn S hs)
    (cert.1 S hs i).1 (cert.1 S hs i).2
  simpa only [countAt, Int.cast_natCast] using le

/-- A certificate bounds every same-quota assignment, even for
    overlapping clusters. See `lem:optimal`. -/
theorem certificate_sound (nn : ∀ S ∈ L, 0 ≤ c S) (cert : Certificate L c h p π τ)
    (same : Quotas p q) : loadCost L c h p ≤ loadCost L c h q := by
  have le := sum_le_sum (s := univ) fun v _ => cert.2 v (q v)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, same.price] at le
  rw [loadCost, loadCost]
  linarith [path_line nn cert q]

def cone (L : Finset (Finset V)) (S : Finset V) := L.filter (fun T => S ⊆ T)

def above (L : Finset (Finset V)) (v : V) := L.filter (fun T => v ∈ T)

omit [Fintype V] in
theorem cone_edge (hs : S ∈ L) : S ∈ cone L S := mem_filter.mpr ⟨hs, Subset.rfl⟩

omit [Fintype V] in
theorem cone_step (hc : C ⊆ L) (ne : C.Nonempty)
    (line : ∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S)
    (upper : ∀ S ∈ C, ∀ T ∈ L, S ⊆ T → T ∈ C) :
    ∃ S ∈ C, C = cone L S := by
  obtain ⟨S, hs, small⟩ := C.exists_min_image card ne
  refine ⟨S, hs, ?_⟩
  ext T
  rw [cone, mem_filter]
  refine ⟨fun ht => ⟨hc ht, ?_⟩, fun h => upper S hs T h.1 h.2⟩
  rcases line S hs T ht with st | ts
  · exact st
  · rw [eq_of_subset_of_card_le ts (small T ht)]

omit [Fintype V] in
theorem telescope_price (φ : Finset (Finset V) → ℝ) (hc : C ⊆ L)
    (line : ∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S)
    (upper : ∀ S ∈ C, ∀ T ∈ L, S ⊆ T → T ∈ C) :
    (∑ S ∈ C, (φ ((cone L S).erase S) - φ (cone L S))) = φ ∅ - φ C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases ne : C.Nonempty
    · obtain ⟨S, hs, eq⟩ := cone_step hc ne line upper
      have up (T) (ht : T ∈ C.erase S) (U) (hu : U ∈ L) (tu : T ⊆ U) : U ∈ C.erase S := by
        have st := (mem_filter.mp (show T ∈ cone L S by rw [← eq]; exact (mem_erase.mp ht).2)).2
        exact mem_erase.mpr ⟨by grind, upper T (mem_erase.mp ht).2 U hu tu⟩
      have e := ih _ (erase_ssubset hs) ((erase_subset _ _).trans hc)
        (fun T ht U hu => line T (mem_erase.mp ht).2 U (mem_erase.mp hu).2) up
      rw [← add_sum_erase _ _ hs, e, ← eq]
      ring
    · simp [not_nonempty_iff_eq_empty.mp ne]

omit [Fintype V] in
theorem above_price (lam : Hierarchy L) (φ : Finset (Finset V) → ℝ) (v : V) :
    (∑ S ∈ L, if v ∈ S then φ ((cone L S).erase S) - φ (cone L S) else 0) =
      φ ∅ - φ (above L v) := by
  rw [← sum_filter]
  refine telescope_price φ (filter_subset _ _) ?_ ?_
  · intro S hs T ht
    obtain ⟨hs, su⟩ := mem_filter.mp hs
    obtain ⟨ht, tu⟩ := mem_filter.mp ht
    exact (lam S hs T ht).imp_right fun h => h.resolve_right fun d => disjoint_left.mp d su tu
  · exact fun S hs T ht st => mem_filter.mpr ⟨ht, st (mem_filter.mp hs).2⟩

end BalancedExchange
