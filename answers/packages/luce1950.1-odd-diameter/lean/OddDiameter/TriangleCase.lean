module

public import OddDiameter.Private

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

lemma Case.short_branch (C : Case G k s t) (hb : Terminal G s b) (hd : Binary G b) :
    ∃ y ∈ G b, ∃ a, Run G y a (t-1) ∧ Fork G s a := by
  obtain ⟨x, hx⟩ := hb
  obtain ⟨T, w, R⟩ := C.root hx
  obtain ⟨y, hy⟩ := R.choose_free
  obtain ⟨a, hf, _, _, hr⟩ := R.free_fork hd hy
  exact ⟨y, T.subtree _ (R.mem_free.mp hy).1, a, hr, hf⟩

lemma Case.not_fork (C : Case G k s t) (ht : t ≤ s) (hb : Terminal G s b) : ¬ Fork G s b := by
  intro hf
  obtain ⟨y, hy, a, hr, ha⟩ := C.short_branch hb (binary_fork C.hs hf)
  obtain ⟨u, hu⟩ := hf.1.2 _ hy
  have := run_distance hu ha.1.1 hr.walk
  have := C.ht
  omega

namespace Arms

variable {R : Root T s t b w} (A : Arms R y z a)

include A

lemma reach_w (ht : t ≤ s) : ∃ u ∈ G a, Run G u w s := by
  obtain ⟨v, hv, hl⟩ := R.back_leaf (A.z_level.ge.trans (cone_le A.rear)) A.w_score
  have hn : v ∉ T.cone y := fun h => A.separate h (cone_sub A.rear hv)
  obtain ⟨u, hu, c, hc, he⟩ := R.escape A.free A.front A.fork A.depth hn hl
  rcases A.branches (hc.ends R.h.enlarge R.stop) with e|e|e
  · exact False.elim (he e)
  · subst c
    exact False.elim (R.not_fork ht ⟨u, hc⟩ A.fork)
  · subst c
    exact ⟨u, hu, hc⟩

lemma w_exit (ht : t ≤ s) (hu : u ∈ T.children w) : Run G u a (t-1) := by
  obtain ⟨v, _, hv⟩ := A.reach_w ht
  obtain ⟨d, hd, c, hc, hf⟩ := R.short_branch ⟨v, hv⟩ A.w_binary
  have hn : d ≠ x := by
    intro e
    subst d
    have := run_distance R.run hf.1.1 hc.walk
    have := R.ht
    omega
  have he : u = d := by
    have hh := T.slots w
    rw [A.w_unused, A.w_degree] at hh
    obtain ⟨p, hp⟩ := card_eq_one.mp (show (T.children w).card = 1 by omega)
    have hd' := A.retained hd hn
    rw [hp, mem_singleton] at hu hd'
    exact hu.trans hd'.symm
  subst d
  rcases A.branches hf.1.1 with e|e|e
  · subst c
    exact False.elim (R.not_fork ht ⟨x, R.run⟩ hf)
  · subst c; exact hc
  · subst c
    exact False.elim (R.not_fork ht ⟨v, hv⟩ hf)

lemma w_exact (ht : t ≤ s) : T.level w = 2*s+1 := by
  obtain ⟨_, ⟨u, hu⟩, _⟩ := (R.back_shape (A.z_level.ge.trans (cone_le A.rear)) A.w_score).2 A.w_inner
  have hw := A.w_level
  have hl := next_level hu
  have he := R.eq
  have hh := R.ht
  have hi := A.w_upper
  by_contra hn
  have ha := R.zero_stay (by omega) (A.w_zero hu) (A.w_exit ht hu).walk (by omega)
  exact A.separate A.front (cone_sub A.rear (cone_sub (cone_child hu) ha.1))

lemma parent_far (ht : t ≤ s) (hp : Walk G w (T.parent w) i) : s+t < i := by
  have hw := A.w_exact ht
  obtain ⟨hm, hn⟩ := A.private_parent
  have hl := next_level hn
  have he := R.eq
  have hh := R.ht
  by_contra! h
  cases i with
  | zero => have := congrArg T.level hp.zero; omega
  | succ i =>
    obtain ⟨u, hu, hr⟩ := hp.first
    by_cases hux : u = x
    · subst u
      have := T.best _ _ hr
      omega
    have hc := A.retained hu hux
    have hd := next_level hc
    by_cases hi : i < t-1
    · have := (R.zero_stay (by omega) (A.w_zero hc) hr (by omega)).2
      omega
    have ht' := A.depth
    have ha := (A.w_exit ht hc).remainder hr (by omega)
    have hx := (R.zero_stay (by omega) A.a_zero ha (by omega)).1
    exact A.separate (cone_sub A.front hx) hm

lemma triangle : t = s+1 := by
  have hh := R.ht
  have he := R.eq
  by_contra hn
  have ht : t ≤ s := by
    have := A.w_level
    have := A.w_upper
    omega
  obtain ⟨u, hu, hr⟩ := A.reach_w ht
  obtain ⟨i, hi, hp⟩ := R.h.close u (T.parent w)
  have hv : s ≤ i := by
    by_contra! h
    have := A.depth
    have hw : Walk G a (T.parent w) (i+1) := .step hu hp
    have ha := (R.zero_stay (by omega) A.a_zero hw (by omega)).1
    exact A.separate (cone_sub A.front ha) A.private_parent.1
  have := A.parent_far ht (hr.remainder hp hv)
  omega

end Arms

theorem short_exception (C : Case G k s t) (hb : Terminal G s b) :
    k % 3 = 0 ∧ Fintype.card V = 4*k+3 ∧ excess G = 3 := by
  obtain ⟨c, ⟨x, hx⟩, hc⟩ := binary_terminal C hb
  obtain ⟨T, w, R⟩ := C.root hx
  obtain ⟨y, z, a, A⟩ := R.arms hc
  have := A.triangle
  have := C.eq
  exact ⟨by omega, A.order, A.excess_three⟩

end OddDiameter.Short
