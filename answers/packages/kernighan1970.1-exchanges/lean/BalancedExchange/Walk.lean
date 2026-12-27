module

public import BalancedExchange.SharpRadius

@[expose] public section
open Finset
namespace BalancedExchange

variable {D E : Type} [DecidableEq E] {R A : Finset E} {s t : E → D}
  {w : E → ℝ} {x y : D} {p q : List E} {e : E}

def Route (R : Finset E) (s t : E → D) : D → List E → D → Prop
  | x, [], y => x = y
  | x, e :: p, y => e ∈ R ∧ s e = x ∧ Route R s t (t e) p y

def Circulation (s t : E → D) (A : Finset E) : Prop :=
  ∀ g : D → ℝ, (∑ e ∈ A, (g (t e) - g (s e))) = 0

def Conservative (R : Finset E) (s t : E → D) (w : E → ℝ) : Prop :=
  ∀ A ⊆ R, Circulation s t A → 0 ≤ ∑ e ∈ A, w e

theorem Route.subset (walk : Route R s t x p y) : p.toFinset ⊆ R := by
  induction p generalizing x with
  | nil => simp
  | cons e p ih =>
    rw [Route] at walk
    rw [List.toFinset_cons]
    exact insert_subset walk.1 (ih walk.2.2)

omit [DecidableEq E] in
theorem Route.append (walk : Route R s t x p y) (mem : e ∈ R) (eq : s e = y) :
    Route R s t x (p ++ [e]) (t e) := by
  induction p generalizing x with
  | nil =>
    rw [Route] at walk
    simp [Route, mem, eq, walk]
  | cons a p ih =>
    rw [Route] at walk
    rw [List.cons_append, Route]
    exact ⟨walk.1, walk.2.1, ih walk.2.2⟩

omit [DecidableEq E] in
theorem Route.split (walk : Route R s t x (p ++ e :: q) y) :
    Route R s t x p (s e) ∧ Route R s t (s e) (e :: q) y := by
  induction p generalizing x with
  | nil =>
    simp only [List.nil_append, Route] at walk
    exact ⟨walk.2.1.symm, by rw [walk.2.1]; exact walk⟩
  | cons a p ih =>
    rw [List.cons_append, Route] at walk
    obtain ⟨left, right⟩ := ih walk.2.2
    exact ⟨by rw [Route]; exact ⟨walk.1, walk.2.1, left⟩, right⟩

omit [DecidableEq E] in
theorem Route.sum (walk : Route R s t x p y) (g : D → ℝ) :
    (p.map fun e => g (t e) - g (s e)).sum = g y - g x := by
  induction p generalizing x with
  | nil => rw [Route] at walk; simp [walk]
  | cons e p ih =>
    rw [Route] at walk
    rw [List.map_cons, List.sum_cons, ih walk.2.2, walk.2.1]
    ring

theorem Route.closed (walk : Route R s t x p x) (simple : p.Nodup) : Circulation s t p.toFinset := by
  intro g
  rw [List.sum_toFinset _ simple, walk.sum, sub_self]

theorem Route.prune (walk : Route R s t x p y) (ok : Conservative R s t w) :
    ∃ q, Route R s t x q y ∧ q.Nodup ∧ (q.map w).sum ≤ (p.map w).sum := by
  induction p generalizing x with
  | nil => exact ⟨[], walk, List.nodup_nil, le_rfl⟩
  | cons e p ih =>
    rw [Route] at walk
    obtain ⟨q, trip, fresh, le⟩ := ih walk.2.2
    by_cases h : e ∈ q
    · obtain ⟨a,b,rfl⟩ := List.append_of_mem h
      obtain ⟨head, tail⟩ := trip.split
      have loop : Route R s t (s e) (e :: a) (s e) := by rw [Route]; exact ⟨walk.1, rfl, head⟩
      have no : (e :: a).Nodup := by
        obtain ⟨l,r,sep⟩ := List.nodup_append.mp fresh
        exact List.nodup_cons.mpr ⟨fun h => sep _ h _ List.mem_cons_self rfl, l⟩
      have nn := ok _ loop.subset (loop.closed no)
      rw [List.sum_toFinset _ no, List.map_cons, List.sum_cons] at nn
      rw [List.map_append, List.sum_append] at le
      refine ⟨e :: b, by rw [← walk.2.1]; exact tail, fresh.of_append_right, ?_⟩
      simp only [List.map_cons, List.sum_cons] at le ⊢
      linarith
    · exact ⟨e :: q, by rw [Route]; exact ⟨walk.1, walk.2.1, trip⟩,
        List.nodup_cons.mpr ⟨h, fresh⟩, by simpa using le⟩

end BalancedExchange
