module

public import PseudoCuts.Edges

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type} [Fintype V] {G H : Graph V} {d : V → ℕ} {U A : Finset V} {R k : ℕ}

theorem supported {u v : V} (hg : G ∈ graphs d) (hp : 0 < G u v) :
    degree (edge u v) ≤ d := by
  obtain ⟨h, rfl⟩ := mem_graphs.mp hg
  exact degree_mono (edge_le h hp)

theorem sum_at (d : V → ℕ) (i j : V) (hd : ∀ x, d x ≤ R) :
    ∑ G ∈ graphs d, G i j ≤ R * freq d i j := by
  unfold freq
  rw [card_filter, mul_sum]
  refine sum_le_sum fun G h ↦ ?_
  have le := (entry_le G i j).trans ((congrFun (mem_graphs.mp h).2 i).le.trans (hd i))
  split <;> simp_all

theorem split_count (d : V → ℕ) (u v x y : V) :
    freq d x y ≤ ∑ G ∈ graphs (d + degree (edge u v)), G u x * G v y := by
  let f := fun H : Graph V ↦ H - edge x y + edge u x + edge v y
  suffices q : freq d x y ≤
      #((graphs (d + degree (edge u v))).filter fun G ↦ 0 < G u x * G v y) by
    rw [card_filter] at q
    exact q.trans (sum_le_sum fun G _ ↦ by split <;> omega)
  refine card_le_card_of_injOn f ?_ ?_
  · intro G hG
    obtain ⟨h, hp⟩ := mem_filter.mp hG
    obtain ⟨hg, rfl⟩ := mem_graphs.mp h
    have hm := edge_le hg hp
    refine mem_filter.mpr ⟨mem_graphs.mpr ⟨((hg.sub (valid_edge x y)).add
      (valid_edge u x)).add (valid_edge v y), ?_⟩, ?_⟩
    · have : degree G = degree (G - edge x y) + degree (edge x y) := by
        rw [← degree_add, tsub_add_cancel_of_le hm]
      unfold f
      rw [this, degree_add, degree_add]
      simp only [degree_edge]
      ac_rfl
    · apply Nat.mul_pos
      · exact (edge_positive u x).trans_le
          ((Nat.le_add_left _ ((G - edge x y) u x)).trans (Nat.le_add_right _ (edge v y u x)))
      · exact (edge_positive v y).trans_le (Nat.le_add_left _ _)
  · intro G hg H hh eq
    obtain ⟨a, b⟩ := mem_filter.mp hg
    obtain ⟨c, e⟩ := mem_filter.mp hh
    have eq' := add_right_cancel (add_right_cancel eq)
    exact (tsub_add_cancel_of_le (edge_le (mem_graphs.mp a).1 b)).symm.trans
      ((congrArg (· + edge x y) eq').trans (tsub_add_cancel_of_le (edge_le (mem_graphs.mp c).1 e)))

theorem switch_residual (hd : ∀ i, d i ≤ R) {u v : V}
    (hle : degree (edge u v) ≤ d) :
    (∑ i, (d - degree (edge u v)) i) * #(graphs (d - degree (edge u v))) ≤
      R ^ 3 * #(graphs d) := by
  let r := d - degree (edge u v)
  have hr (i : V) : r i ≤ R := (Nat.sub_le _ _).trans (hd i)
  have hd' : r + degree (edge u v) = d := tsub_add_cancel_of_le hle
  change (∑ i, r i) * #(graphs r) ≤ _
  calc
    _ = ∑ x, ∑ y, ∑ G ∈ graphs r, G x y := by
      rw [sum_mul]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_comm, show r x * #(graphs r) = ∑ _ ∈ graphs r, r x by simp [mul_comm]]
      exact sum_congr rfl fun G hG ↦ (congrFun (mem_graphs.mp hG).2 x).symm
    _ ≤ ∑ x, ∑ y, R * ∑ G ∈ graphs d, G u x * G v y := by
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ (sum_at r x y hr).trans ?_
      have h := split_count r u v x y
      rw [hd'] at h
      exact Nat.mul_le_mul_left _ h
    _ = R * ∑ G ∈ graphs d, degree G u * degree G v := by
      simp only [← mul_sum]
      congr 1
      simp_rw [sum_comm (s := univ) (t := graphs d)]
      apply sum_congr rfl
      intro G _
      simp [degree, sum_mul, mul_sum]
      rw [sum_comm]
    _ ≤ R * (#(graphs d) * (R * R)) := by
      refine Nat.mul_le_mul_left _ (sum_upper _ fun G hG ↦ ?_)
      rw [(mem_graphs.mp hG).2]
      exact Nat.mul_le_mul (hd u) (hd v)
    _ = _ := by ring

/-- Splitting a residual edge bounds the frequency of any prescribed edge. See `lem:switch`. -/
theorem switch {V : Type} [Fintype V] {d : V → ℕ} {R : ℕ}
    (hd : ∀ i, d i ≤ R) (u v : V) :
    (∑ i, d i) * #((graphs d).filter fun G ↦ 0 < G u v) ≤ (R ^ 3 + 2) * #(graphs d) := by
  change _ * freq d u v ≤ _
  by_cases h : degree (edge u v) ≤ d
  · have hv : (∑ i, d i) = (∑ i, (d - degree (edge u v)) i) + 2 := by
      calc
        _ = ∑ i, ((d - degree (edge u v)) + degree (edge u v)) i := by
          rw [tsub_add_cancel_of_le h]
        _ = _ := by simp only [Pi.add_apply, sum_add_distrib, sum_degree_edge]
    rw [hv, add_mul, add_mul]
    apply Nat.add_le_add _ (Nat.mul_le_mul_left _ freq_le)
    rw [freq_eq h]
    exact switch_residual hd h
  · have e : freq d u v = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ hg hp ↦ h (supported hg hp))
    simp [e]

end PseudoCuts
