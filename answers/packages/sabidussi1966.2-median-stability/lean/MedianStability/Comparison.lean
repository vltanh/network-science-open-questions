module

public import MedianStability.Defs

public section

open SimpleGraph Finset

namespace MedianStability

variable {V : Type*} {G H : SimpleGraph V} {x z w : V}

theorem insert_improves (hc : G.Connected) (x z : V) : Improves G (G ⊔ edge x z) x := by
  refine ⟨hc.mono le_sup_left, ?_, fun v ↦ (hc x v).dist_anti le_sup_left⟩
  intro u v a
  rw [sup_adj, edge_adj] at a
  rcases a with a | ⟨(⟨rfl, _⟩ | ⟨_, rfl⟩), _⟩
  · exact .inl a
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- An old shortest path toward x cannot traverse the removed edge from w to z. -/
theorem switch_improves (hc : G.Connected) (hxz : x ≠ z) (hw : G.dist x w ≤ G.dist x z) :
    Improves G (switch G x z w) x := by
  let J := switch G x z w
  have join : J.Adj x z := (sup_adj ..).2 (.inr ((edge_adj ..).2 ⟨.inl ⟨rfl,rfl⟩, hxz⟩))
  have bound (v : V) : J.Reachable v x ∧ J.dist v x ≤ G.dist v x := by
    induction n : G.dist v x using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases vx : v = x
      · subst v
        exact ⟨.refl _, by simp_all⟩
      by_cases vz : v = z
      · subst v
        have := hc.pos_dist_of_ne vx
        exact ⟨join.symm.reachable, by rw [dist_eq_one_iff_adj.mpr join.symm]; omega⟩
      obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v x
      obtain ⟨u, vu, q, rfl⟩ := p.exists_eq_cons_of_ne vx
      rw [Walk.length_cons] at hp
      have hq := dist_le q
      have kept : J.Adj v u := by
        apply (sup_adj ..).2
        refine .inl ((sdiff_adj ..).2 ⟨vu, ?_⟩)
        rw [edge_adj]
        rintro ⟨(⟨a, _⟩ | ⟨rfl, rfl⟩), _⟩
        · exact vz a
        · rw [dist_comm (u := x) (v := v), dist_comm (u := x) (v := u)] at hw
          omega
      obtain ⟨hr, hd⟩ := ih (G.dist u x) (by omega) u rfl
      refine ⟨kept.reachable.trans hr, ?_⟩
      have h := kept.reachable.dist_triangle_left x
      rw [dist_eq_one_iff_adj.mpr kept] at h
      omega
  refine ⟨(connected_iff_exists_forall_reachable J).2 ⟨x, fun v ↦ (bound v).1.symm⟩, ?_, ?_⟩
  · intro u v a
    rw [switch, sup_adj, sdiff_adj, edge_adj x z] at a
    rcases a with ⟨a, _⟩ | ⟨(⟨rfl, _⟩ | ⟨_, rfl⟩), _⟩
    · exact .inl a
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · intro v
    rw [dist_comm, dist_comm (G := G)]
    exact (bound v).2

/-- Every walk either pays the old distance or pays for a visit to x. -/
private theorem detour (hc : G.Connected) (h : Improves G H x) {a b : V} (p : H.Walk a b) :
    G.dist a b ≤ p.length ∨ H.dist a x + H.dist x b ≤ p.length := by
  induction p with
  | nil => exact .inl (by simp)
  | @cons u v t huv p ih =>
    rw [Walk.length_cons]
    have hv := dist_le p
    have hu : H.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
    rcases h.2.1 u v huv with old | rfl | rfl
    · rcases ih with d | d
      · have tri := hc.dist_triangle (u := u) (v := v) (w := t)
        rw [dist_eq_one_iff_adj.mpr old] at tri
        exact .inl (by omega)
      · have tri := h.1.dist_triangle (u := u) (v := v) (w := x)
        exact .inr (by omega)
    · have tri := h.1.dist_triangle (u := u) (v := v) (w := t)
      right
      rw [dist_self]
      omega
    · exact .inr (by omega)

/-- Along a route to x, keep only the first new edge encountered. -/
private theorem one_route {y : V} (h : Improves G H x)
    (p : H.Walk y x) :
    ∃ z, edge x z ≤ H ∧ (G ⊔ edge x z).dist y x ≤ p.length := by
  induction heq : p.length using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    by_cases hy : y = x
    · subst y
      exact ⟨x, (edge_le_iff H).mpr (.inl rfl), by simp⟩
    obtain ⟨u, yu, q, rfl⟩ := p.exists_eq_cons_of_ne hy
    rw [Walk.length_cons] at heq
    rcases h.2.1 y u yu with old | e | eqx
    · obtain ⟨z, ez, short⟩ := ih q.length (by omega) q rfl
      have step : (G ⊔ edge x z).Adj y u := (sup_adj ..).2 (.inl old)
      have t := step.reachable.dist_triangle_left x
      rw [dist_eq_one_iff_adj.mpr step] at t
      exact ⟨z, ez, by omega⟩
    · exact (hy e).elim
    · subst u
      have step : (G ⊔ edge x y).Adj y x :=
        (sup_adj ..).2 (.inr ((edge_adj ..).2 ⟨.inr ⟨rfl,rfl⟩, hy⟩))
      exact ⟨y, (edge_le_iff H).mpr (.inr yu.symm), by
        rw [dist_eq_one_iff_adj.mpr step]
        omega⟩
/-- A single insertion from a batch realizes the worst comparison against y pointwise. -/
theorem single_edge (hc : G.Connected) (sub : G ≤ H) (h : Improves G H x) (y : V) :
    ∃ z, edge x z ≤ H ∧ ∀ v,
      ((G ⊔ edge x z).dist y v : ℤ) - (G ⊔ edge x z).dist x v ≤
        (H.dist y v : ℤ) - H.dist x v := by
  obtain ⟨p, hp⟩ := h.1.exists_walk_length_eq_dist y x
  obtain ⟨z, ez, yz⟩ := one_route h p
  rw [hp] at yz
  refine ⟨z, ez, fun v ↦ ?_⟩
  have c : (G ⊔ edge x z).Connected := hc.mono le_sup_left
  have far := (c x v).dist_anti (sup_le sub ez)
  have old := (hc y v).dist_anti (show G ≤ G ⊔ edge x z from le_sup_left)
  have tri := c.dist_triangle (u := y) (v := x) (w := v)
  obtain ⟨q, hq⟩ := h.1.exists_walk_length_eq_dist y v
  have d := detour hc h q
  rw [hq] at d
  omega

variable [Fintype V]

/-- Testing one insertion at a time characterizes safety for all batches. -/
theorem all_insertions_iff (hc : G.Connected) (x : V) :
    (∀ H : SimpleGraph V, G ≤ H → Improves G H x → Median H x) ↔
      ∀ z, Median (G ⊔ edge x z) x := by
  constructor
  · exact fun h z ↦ h _ le_sup_left (insert_improves hc x z)
  intro hs H sub h y
  obtain ⟨z, _, bound⟩ := single_edge hc sub h y
  have a := sum_le_sum (s := univ) (fun v _ ↦ bound v)
  rw [sum_sub_distrib, sum_sub_distrib] at a
  have b := hs z y
  unfold total at b ⊢
  omega

omit [Fintype V] in
theorem point_bound (hc : G.Connected) (h : Improves G H x) (y v : V) :
    max (-(H.dist x y : ℤ)) (min (H.dist x y : ℤ) ((G.dist y v : ℤ) - G.dist x v)) ≤
      (H.dist y v : ℤ) - H.dist x v := by
  have t := h.1.dist_triangle (u := x) (v := y) (w := v)
  have gain := h.2.2 v
  obtain ⟨p, hp⟩ := h.1.exists_walk_length_eq_dist y v
  have d := detour hc h p
  rw [hp, dist_comm (u := y) (v := x)] at d
  omega

theorem margin_bound (hc : G.Connected) (h : Improves G H x) (y : V) :
    margin G x y (H.dist x y) ≤ total H y - total H x := by
  unfold margin total
  rw [← sum_sub_distrib]
  exact sum_le_sum fun v _ ↦ point_bound hc h y v

theorem preserves (hc : G.Connected) (h : Improves G H x)
    (hm : ∀ y, ∀ r : ℕ, 1 ≤ r → r ≤ G.dist x y → 0 ≤ margin G x y r) :
    Median H x := by
  intro y
  by_cases e : x = y
  · exact le_of_eq (congrArg (total H) e)
  have := le_trans (hm y _ (h.1.pos_dist_of_ne e) (h.2.2 y)) (margin_bound hc h y)
  omega

theorem margin_neg (G : SimpleGraph V) (x y : V) (r : ℕ) :
    margin G y x r = -margin G x y r := by
  unfold margin
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro v _
  omega

theorem endpoint_gap (hc : G.Connected) (x y : V) :
    total (G ⊔ edge x y) y - total (G ⊔ edge x y) x = margin G x y 1 := by
  by_cases e : x = y
  · subst y
    have := margin_neg G x x 1
    omega
  have adj : (G ⊔ edge x y).Adj x y :=
    (sup_adj ..).2 (.inr ((edge_adj ..).2 ⟨.inl ⟨rfl, rfl⟩, e⟩))
  have h1 := margin_bound hc (insert_improves hc x y) y
  have h2 := margin_bound hc (insert_improves hc y x) x
  rw [dist_eq_one_iff_adj.mpr adj] at h1
  rw [edge_comm y x, dist_eq_one_iff_adj.mpr adj.symm, margin_neg] at h2
  omega

theorem margin_full (hc : G.Connected) (x y : V) :
    margin G x y (G.dist x y) = total G y - total G x := by
  unfold margin total
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  have a := hc.dist_triangle (u := x) (v := y) (w := v)
  have b := hc.dist_triangle (u := y) (v := x) (w := v)
  rw [dist_comm (u := y) (v := x)] at b
  omega

theorem unbeaten_iff (G : SimpleGraph V) (x : V) :
    Unbeaten G x ↔ ∀ y, 0 ≤ margin G x y 1 := by
  unfold Unbeaten margin
  apply forall_congr'
  intro y
  apply iff_of_eq
  congr 1
  apply sum_congr rfl
  intro v _
  split_ifs <;> omega

/-- At eccentricity at most two the full gap dominates the unit margin.
The two candidates' corrections cancel. -/
theorem unit_le_total (hc : G.Connected) (hr : ∀ v, G.dist x v ≤ 2) (y : V) :
    margin G x y 1 ≤ total G y - total G x := by
  classical
  by_cases e : x = y
  · subst y
    have := margin_neg G x x 1
    omega
  let k := (G.dist x y : ℤ) - 1
  have adj (v : V) (_ : v ∈ univ) :
      max (-(1 : ℤ)) (min 1 ((G.dist y v : ℤ) - G.dist x v)) +
        (if v = x then k else 0) - (if v = y then k else 0) ≤
        (G.dist y v : ℤ) - G.dist x v := by
    have p := hc.pos_dist_of_ne e
    by_cases vx : v = x
    · subst v
      simp only [k, dist_self, dist_comm (u := y) (v := x), ite_true, ite_eq_right e]
      omega
    by_cases vy : v = y
    · subst v
      simp only [k, dist_self, ite_true, ite_eq_right vx]
      omega
    have := hc.pos_dist_of_ne (Ne.symm vy)
    have := hr v
    simp only [ite_eq_right vx, ite_eq_right vy]
    omega
  have t := sum_le_sum adj
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
    add_sub_cancel_right] at t
  simpa [margin, total] using t

theorem stable_iff (hc : G.Connected) (hr : ∀ v, G.dist x v ≤ 2) :
    (∀ H : SimpleGraph V, Improves G H x → Median H x) ↔ Unbeaten G x := by
  rw [unbeaten_iff]
  constructor
  · intro all y
    rw [← endpoint_gap hc x y]
    exact sub_nonneg.mpr (all _ (insert_improves hc x y) y)
  · intro votes H h
    apply preserves hc h
    intro y r hr₁ hr₂
    rcases eq_or_ne r 1 with rfl | hn
    · exact votes y
    · have := hr y
      rw [show r = G.dist x y by omega, margin_full hc]
      exact (votes y).trans (unit_le_total hc hr y)

end MedianStability
