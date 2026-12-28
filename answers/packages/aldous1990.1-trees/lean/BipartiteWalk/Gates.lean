module

public import BipartiteWalk.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BipartiteWalk

variable {V : Type} {s : Finset V} {p : V → V} {x y z a b u v : V} {c : V → Bool}

lemma Gate.unique (h : Gate s p x y) (k : Gate s p x z) : y = z := by
  induction h with
  | stop hu => cases k <;> first | rfl | contradiction
  | next hu _ ih => cases k <;> first | contradiction | exact ih ‹_›

lemma Gate.inside (h : Gate s p x y) : p y ∈ s := by
  induction h with
  | stop h => exact h
  | next _ _ ih => exact ih

lemma Gate.outside (h : Gate s p x y) (hx : x ∉ s) : y ∉ s := by
  induction h with
  | stop _ => exact hx
  | next h _ ih => exact ih h

lemma gate_spec (hp : Forest c s p) (x : V) : Gate s p x (gate s p x) := by
  unfold gate
  rw [dite_eq_left (hp.2.2 x)]
  exact (hp.2.2 x).choose_spec

lemma owner_mem (hp : Forest c s p) (x : V) : owner s p x ∈ s :=
  (gate_spec hp x).inside

lemma gate_old (hp : Forest c s p) (hx : x ∈ s) : gate s p x = x := by
  exact (gate_spec hp x).unique (.stop (by rwa [hp.1 _ hx]))

lemma owner_old (hp : Forest c s p) (hx : x ∈ s) : owner s p x = x := by
  rw [owner, gate_old hp hx, hp.1 x hx]

variable [LinearOrder V]

lemma Gate.prune (h : Gate s p v u) (hz : p y ∈ s) :
    ∃ w, Gate (insert y s) (close p y) v w ∧
      close p y w = if u = y then y else p u := by
  induction h with
  | @stop v h =>
    refine ⟨v,.stop ?_,?_⟩
    · by_cases e : v = y <;> simp [close,e,h,Function.update_of_ne]
    · by_cases e : v = y <;> simp [close,e,Function.update_of_ne]
  | @next v u h e ih =>
    have hv : v ≠ y := fun a ↦ h (a.symm ▸ hz)
    have hv' : close p y v = p v := Function.update_of_ne hv ..
    by_cases a : p v = y
    · have hu : u = p v := e.unique (.stop (a.symm ▸ hz))
      exact ⟨v,.stop (by simp [hv',a]),by simp [hv',hu,a]⟩
    · obtain ⟨w,hw,eq⟩ := ih
      exact ⟨w,.next (by simp [hv',a,h]) (by rwa [hv']),eq⟩

lemma prune (hp : Forest c s p) (hy : y ∉ s) (hz : p y ∈ s) :
    Forest c (insert y s) (close p y) := by
  refine ⟨?_,?_,fun v ↦ ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | h
    · simp [close]
    · simpa [close,Function.update_of_ne (show v ≠ y from by grind)] using hp.1 v h
  · intro v hv
    rw [mem_insert, not_or] at hv
    rw [close,Function.update_of_ne hv.1]
    exact hp.2.1 v hv.2
  · obtain ⟨w,h,_⟩ := (gate_spec hp v).prune hz
    exact ⟨w,h⟩

lemma prune_owner (hp : Forest c s p) (hy : y ∉ s) (hz : p y ∈ s) (v : V) :
    owner (insert y s) (close p y) v =
      if gate s p v = y then y else owner s p v := by
  obtain ⟨_,h,he⟩ := (gate_spec hp v).prune hz
  rw [owner, (gate_spec (prune hp hy hz) v).unique h]
  exact he

lemma Gate.join (h : Gate (insert y s) p v u) (hy : y ∉ s) (hz : z ∈ s) :
    ∃ w, Gate s (Function.update p y z) v w := by
  induction h with
  | @stop v h =>
    by_cases e : v = y
    · exact ⟨v,.stop (by simpa [e] using hz)⟩
    rcases mem_insert.mp h with he | he
    · exact ⟨y,.next (by simpa [Function.update_of_ne e,he] using hy)
        (by rw [Function.update_of_ne e,he]; exact .stop (by simpa using hz))⟩
    · exact ⟨v,.stop (by simpa [Function.update_of_ne e] using he)⟩
  | @next v u h _ ih =>
    by_cases e : v = y
    · exact ⟨v,.stop (by simpa [e] using hz)⟩
    obtain ⟨w,hw⟩ := ih
    rw [mem_insert,not_or] at h
    exact ⟨w,.next (by rw [Function.update_of_ne e]; exact h.2)
      (by rwa [Function.update_of_ne e])⟩

lemma join (hp : Forest c (insert y s) p) (hy : y ∉ s) (hz : z ∈ s) (hc : c z = !c y) :
    Forest c s (Function.update p y z) := by
  refine ⟨?_,?_,fun v ↦ (gate_spec hp v).join hy hz⟩
  · intro v hv
    rw [Function.update_of_ne (show v ≠ y from by grind)]
    exact hp.1 v (mem_insert_of_mem hv)
  · intro v hv
    by_cases e : v = y
    · simpa [e] using hc
    rw [Function.update_of_ne e]
    exact hp.2.1 v (by simp [e,hv])

end BipartiteWalk
