module

public import MatchingRatio.Bridge

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

noncomputable def sideLevels (G : Edges V) (b : Finset V → ℝ) (H : Finset V) :=
  H.image (height G b)

noncomputable def sideScale (G : Edges V) (K : ℝ) := 1 + 4 * #G * K

omit [Fintype V] [DecidableEq V] in
theorem Model.side_ge (h : Model G b K) : 1 ≤ sideScale G K := by
  have kp := h.pos
  exact le_add_of_nonneg_right (by positivity)

theorem Model.next (h : Model G b K) (s : Split G H) (uh : u ∈ H)
    (ha : 2 < height G b u) :
    ∃ k ∈ H, height G b k < height G b u ∧
      height G b u ≤ sideScale G K * height G b k := by
  classical
  let A := H.filter fun x => height G b u ≤ height G b x
  have sub : A ⊆ H := filter_subset _ _
  have hi (x) (hx : x ∈ A) : height G b u ≤ height G b x := (mem_filter.mp hx).2
  have ua : u ∈ A := mem_filter.mpr ⟨uh,le_rfl⟩
  have p : (H \ A).Nonempty := by
    by_contra no
    have all (k) (kh : k ∈ H) (ka : k ∉ A) : height G b k ≤ 0 :=
      (no ⟨k,mem_sdiff.mpr ⟨kh,ka⟩⟩).elim
    have bad := h.descent s sub hi ha ua all le_rfl
    rw [mul_zero] at bad
    exact not_le_of_gt (h.h_pos u) bad
  obtain ⟨k,hk,top⟩ := exists_max_image _ (height G b) p
  have lo (x) (hx : x ∈ H) (a : x ∉ A) := top x (mem_sdiff.mpr ⟨hx,a⟩)
  obtain ⟨kh,ka⟩ := mem_sdiff.mp hk
  have lk := h.h_nn k
  refine ⟨k,kh,lt_of_not_ge (fun eq => ka (mem_filter.mpr ⟨kh,eq⟩)),?_⟩
  exact (h.descent s sub hi ha ua lo lk).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) lk)

theorem Model.side_bound (h : Model G b K) (s : Split G H) (uh : u ∈ H) :
    height G b u ≤ 2 * sideScale G K ^ (#(sideLevels G b H) - 1) := by
  classical
  let Q := sideLevels G b H
  let L (v : V) := Q.filter (fun t => t < height G b v)
  have inQ (v) (a : v ∈ H) : height G b v ∈ Q := mem_image.mpr ⟨v,a,rfl⟩
  have drop (v w) (a : w ∈ H) (l : height G b w < height G b v) :
      #(L w) < #(L v) := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro r hr
      have m := mem_filter.mp hr
      exact mem_filter.mpr ⟨m.1,m.2.trans l⟩
    intro sub
    have m := sub (mem_filter.mpr ⟨inQ w a,l⟩)
    exact lt_irrefl _ (mem_filter.mp m).2
  have a : #(L u) < #Q := by
    apply card_lt_card
    exact ⟨filter_subset _ _,fun sub => lt_irrefl _ (mem_filter.mp (sub (inQ u uh))).2⟩
  have ind (n : ℕ) (v : V) (hv : v ∈ H) (r : #(L v) ≤ n) :
      height G b v ≤ 2 * sideScale G K ^ n := by
    induction n using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      rcases le_or_gt (height G b v) 2 with le|gt
      · exact le.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h.side_ge))
      obtain ⟨w,hw,lt,step⟩ := h.next s hv gt
      have bnd := lt_of_lt_of_le (drop v w hw lt) r
      have aux := ih (#(L w)) bnd w hw le_rfl
      have p := h.side_ge
      calc
        _ ≤ _ := step
        _ ≤ sideScale G K * (2 * sideScale G K ^ #(L w)) :=
          mul_le_mul_of_nonneg_left aux (zero_le_one.trans p)
        _ = 2 * sideScale G K ^ (#(L w)+1) := by ring
        _ ≤ _ := by gcongr; exact bnd
  exact ind (#Q - 1) u uh (by omega)

end MatchingRatio
