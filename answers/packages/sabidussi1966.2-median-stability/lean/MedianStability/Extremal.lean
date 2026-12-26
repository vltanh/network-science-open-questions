module

public import MedianStability.Comparison
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open SimpleGraph Finset

namespace MedianStability

variable {V : Type*} {G H : SimpleGraph V} {x z w : V}

private theorem middle (hc : G.Connected) (hz : G.dist x z = 2) :
    ∃ a, G.Adj x a ∧ G.Adj z a := by
  have he : G.edist x z = 2 := by rw [← (hc x z).coe_dist_eq_edist, hz]; rfl
  obtain ⟨a, ha⟩ := (edist_eq_two_iff.mp he).2.2
  exact ⟨a, G.mem_commonNeighbors.mp ha⟩

private def cost (a : ℤ) : ℤ := 1 + 3 * max (-1) (min 1 a) - 2 * a

private noncomputable def diff (G : SimpleGraph V) (x z v : V) : ℤ :=
  (G.dist z v : ℤ) - G.dist x v

private theorem diff_le (hc : G.Connected) (xz : G.dist x z = 2) (v : V) :
    -2 ≤ diff G x z v ∧ diff G x z v ≤ 2 := by
  have h := hc.dist_triangle (u := z) (v := x) (w := v)
  have g := hc.dist_triangle (u := x) (v := z) (w := v)
  rw [dist_comm (u := z) (v := x)] at h
  unfold diff
  omega

variable [Fintype V]

private theorem diff_sum (G : SimpleGraph V) (x z : V) :
    ∑ v, diff G x z v = total G z - total G x := by
  simp only [diff, total, sum_sub_distrib]

private theorem cost_sum (G : SimpleGraph V) (x z : V) :
    ∑ v, cost (diff G x z v) =
      (Fintype.card V : ℤ) + 3 * margin G x z 1 - 2 * (total G z - total G x) := by
  simp only [cost, sum_add_distrib, sum_sub_distrib, ← mul_sum, diff_sum, margin,
    Nat.cast_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rfl

/-- With a small total cost, the neighbors of x within distance two of z are
common neighbors, covered by w and one further choice (possibly w itself). -/
private theorem cover (hc : G.Connected) (xz : G.dist x z = 2) (xw : G.Adj x w) (zw : G.Adj z w)
    (low : ∑ v, cost (diff G x z v) ≤ 4) :
    ∃ u, G.Adj x u ∧ G.Adj z u ∧ ∀ a, G.Adj x a → G.dist z a ≤ 2 → a = w ∨ a = u := by
  classical
  let f (v : V) := cost (diff G x z v) - (if v = z then 2 else 0) - (if v = w then 1 else 0)
  have all : ∑ v, f v ≤ 1 := by
    simp only [f, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    omega
  have nn (v : V) (_ : v ∈ univ) : 0 ≤ f v := by
    by_cases vz : v = z
    · subst v
      simp [f, diff, cost, xz, zw.ne]
    by_cases vw : v = w
    · subst v
      simp [f, diff, cost, vz, dist_eq_one_iff_adj.mpr xw, dist_eq_one_iff_adj.mpr zw]
    have := diff_le hc xz v
    simp only [f, ite_eq_right vz, ite_eq_right vw, cost]
    omega
  have pos (a : V) (aw : a ≠ w) (xa : G.Adj x a) (za : G.dist z a ≤ 2) :
      1 ≤ f a ∧ G.Adj z a := by
    have az : a ≠ z := by
      rintro rfl
      have := dist_eq_one_iff_adj.mpr xa
      omega
    have le := (single_le_sum nn (mem_univ a)).trans all
    have zp := hc.pos_dist_of_ne az.symm
    simp only [f, cost, diff, ite_eq_right az, ite_eq_right aw, dist_eq_one_iff_adj.mpr xa,
      dist_eq_one_iff_adj.symm] at le ⊢
    omega
  by_cases more : ∃ u, u ≠ w ∧ G.Adj x u ∧ G.dist z u ≤ 2
  · obtain ⟨u, uw, xu, zu⟩ := more
    obtain ⟨pu, zu'⟩ := pos u uw xu zu
    refine ⟨u, xu, zu', ?_⟩
    intro a xa za
    by_cases aw : a = w
    · exact .inl aw
    right
    by_contra au
    have pair := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ {a,u})
      (fun v hv _ ↦ nn v hv)
    rw [sum_pair au] at pair
    have := pos a aw xa za
    omega
  · refine ⟨w, xw, zw, ?_⟩
    intro a xa za
    exact .inl (by_contra fun aw ↦ more ⟨a,aw,xa,za⟩)

omit [Fintype V] in
private theorem neighbor [DecidableEq V] (hc : G.Connected) (xw : G.Adj x w) (v : V) :
    diff G x w v + (if v = w then 2 else 0) ≤ 1 := by
  by_cases vw : v = w
  · subst v
    simp [diff, dist_eq_one_iff_adj.mpr xw]
  have t := hc.dist_triangle (u := w) (v := x) (w := v)
  rw [dist_eq_one_iff_adj.mpr xw.symm] at t
  simp only [diff, ite_eq_right vw]
  omega

omit [Fintype V] in
/-- Voters one step closer to z than x must be adjacent to a covering vertex. -/
private theorem charge [DecidableEq V] {u : V} (hc : G.Connected) (xz : G.dist x z = 2)
    (hr : ∀ v, G.dist x v ≤ 2)
    (xw : G.Adj x w) (zw : G.Adj z w) (xu : G.Adj x u) (zu : G.Adj z u)
    (cov : ∀ a, G.Adj x a → G.dist z a ≤ 2 → a = w ∨ a = u) (v : V) :
    diff G x w v + diff G x u v ≤ diff G x z v + 2 * cost (diff G x z v) -
      (if v = z then 4 else 0) - (if v = w then 2 else 0) - (if v = u then 2 else 0) := by
  by_cases vz : v = z
  · subst v
    simp [diff, cost, xz, zw.ne, zu.ne, dist_eq_one_iff_adj.mpr zw.symm,
      dist_eq_one_iff_adj.mpr zu.symm]
  have h := diff_le hc xz v
  have zp := hc.pos_dist_of_ne (Ne.symm vz)
  have xe := hr v
  by_cases b : diff G x z v = -1
  · unfold diff at b
    have xv : G.dist x v = 2 := by omega
    have zv : G.dist z v = 1 := by omega
    obtain ⟨a, xa, va⟩ := middle hc xv
    have za := hc.dist_triangle (u := z) (v := v) (w := a)
    rw [dist_eq_one_iff_adj.mpr va] at za
    have dw := hc.dist_triangle (u := w) (v := z) (w := v)
    have du := hc.dist_triangle (u := u) (v := z) (w := v)
    rw [dist_eq_one_iff_adj.mpr zw.symm] at dw
    rw [dist_eq_one_iff_adj.mpr zu.symm] at du
    have vw : v ≠ w := by rintro rfl; have := dist_eq_one_iff_adj.mpr xw; omega
    have vu : v ≠ u := by rintro rfl; have := dist_eq_one_iff_adj.mpr xu; omega
    simp only [diff, cost, ite_eq_right vz, ite_eq_right vw, ite_eq_right vu]
    have av := dist_eq_one_iff_adj.mpr va.symm
    rcases cov a xa (by omega) with rfl | rfl <;> omega
  · have lw := neighbor hc xw v
    have lu := neighbor hc xu v
    have lo : -1 ≤ diff G x z v := by unfold diff; omega
    simp only [cost, ite_eq_right vz]
    omega

/-- The sharp constraint on the unit margin against a vertex at distance two. -/
theorem sharp_margin (hc : G.Connected) (hr : ∀ v, G.dist x v ≤ 2)
    (hx : ∀ v, v ≠ x → total G x < total G v) (hz : G.dist x z = 2) :
    7 ≤ (Fintype.card V : ℤ) + 3 * margin G x z 1 := by
  classical
  obtain ⟨w, xw, zw⟩ := middle hc hz
  have gap := hx z (by rintro rfl; simp at hz)
  have eqn := cost_sum G x z
  by_contra bad
  obtain ⟨u, xu, zu, cov⟩ := cover hc hz xw zw (by omega)
  have le := sum_le_sum (s := univ) (fun v _ ↦ charge hc hz hr xw zw xu zu cov v)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, diff_sum, sum_ite_eq',
    mem_univ, ite_true] at le
  have := hx w xw.ne.symm
  have := hx u xu.ne.symm
  omega

private theorem beats {y : V} (hc : G.Connected) (hr : ∀ v, G.dist x v ≤ 2)
    (hx : ∀ v, v ≠ x → total G x < total G v) (h : Improves G H x)
    (lose : total H y < total H x) :
    G.dist x y = 2 ∧ H.dist x y = 1 := by
  have n : x ≠ y := by rintro rfl; omega
  have old := hx y n.symm
  have l := margin_bound hc h y
  have d : H.dist x y ≠ G.dist x y := by
    intro eq
    rw [eq, margin_full hc] at l
    omega
  have := hr y
  have := h.2.2 y
  have := h.1.pos_dist_of_ne n
  omega

/-- Quantitative loss under every allowed improvement, including batches of insertions. -/
theorem loss_bound {y : V} (hc : G.Connected) (hr : ∀ v, G.dist x v ≤ 2)
    (hx : ∀ v, v ≠ x → total G x < total G v) (h : Improves G H x)
    (lose : total H y < total H x) :
    3 * (total H x - total H y) + 7 ≤ (Fintype.card V : ℤ) := by
  obtain ⟨xy, new⟩ := beats hc hr hx h lose
  have gap := margin_bound hc h y
  rw [new] at gap
  have := sharp_margin hc hr hx xy
  omega

/-- Losing an old neighbor of the rival improves the comparison by at least one. -/
private theorem missing (hc : G.Connected) (hr : ∀ v, G.dist x v ≤ 2) (h : Improves G H x)
    (new : H.dist x z = 1) (old : G.Adj z w) (gone : ¬ H.Adj z w) :
    margin G x z 1 + 1 ≤ total H z - total H x := by
  classical
  have le (v : V) (_ : v ∈ univ) :
      max (-(1 : ℤ)) (min 1 (diff G x z v)) + (if v = w then (1 : ℤ) else 0) ≤
        diff H x z v := by
    by_cases eq : v = w
    · subst v
      have b := hr w
      have c := h.2.2 w
      have p := h.1.pos_dist_of_ne old.ne
      have ne := mt dist_eq_one_iff_adj.mp gone
      simp only [diff, dist_eq_one_iff_adj.mpr old, ite_true]
      omega
    have pt := point_bound hc h z v
    rw [new] at pt
    simpa [eq, diff] using pt
  have b := sum_le_sum le
  rw [sum_add_distrib, diff_sum] at b
  simpa [margin, diff] using b

/-- The switch costs the pivot an additional unit compared with direct insertion. -/
theorem switch_bound {y : V} (hc : G.Connected) (hr : ∀ v, G.dist x v ≤ 2)
    (hx : ∀ v, v ≠ x → total G x < total G v)
    (hne : x ≠ z) (zw : G.Adj z w) (fresh : ¬ G.Adj x z)
    (lose : total (switch G x z w) y < total (switch G x z w) x) :
    y = z ∧ 3 * (total (switch G x z w) x - total (switch G x z w) y) + 10 ≤
      (Fintype.card V : ℤ) := by
  have xz : G.dist x z = 2 := by
    have := hc.pos_dist_of_ne hne
    have := hr z
    have := mt dist_eq_one_iff_adj.mp fresh
    omega
  have h := switch_improves hc hne ((hr w).trans xz.ge)
  obtain ⟨xy, new⟩ := beats hc hr hx h lose
  have yz : y = z := by
    have a := dist_eq_one_iff_adj.mp new
    rw [switch, sup_adj, sdiff_adj, edge_adj x z] at a
    rcases a with ⟨old, _⟩ | ⟨(⟨_, e⟩ | ⟨e, _⟩), _⟩
    · have := dist_eq_one_iff_adj.mpr old
      omega
    · exact e
    · exact (hne e).elim
  subst y
  have gone : ¬ (switch G x z w).Adj z w := by
    rw [switch, sup_adj, sdiff_adj, edge_adj z w, edge_adj x z]
    rintro (⟨_, e⟩ | ⟨(⟨e, _⟩ | ⟨_, e⟩), _⟩)
    · exact e ⟨.inl ⟨rfl, rfl⟩, zw.ne⟩
    · exact hne e.symm
    · exact fresh (e ▸ zw.symm)
  have := missing hc hr h new zw gone
  have := sharp_margin hc hr hx xz
  exact ⟨rfl, by omega⟩

end MedianStability
