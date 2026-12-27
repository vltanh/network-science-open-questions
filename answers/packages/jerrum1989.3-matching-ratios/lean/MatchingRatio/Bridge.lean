module

public import MatchingRatio.Front

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {k : V} {a l : ℝ}

theorem Model.bridge_count (h : Model G b K) (s : Split G H) (uh : u ∈ H) (kh : k ∈ H)
    (xh : x ∈ H) (xy : ({x,y} : Finset V) ∈ G) (eg : ({k,y} : Finset V) ∈ G)
    (ne : u ≠ z) (xa : a ≤ height G b x) :
    freq G b {u,z} {k,y} * a ≤ b {k,y} * (4 * height G b u * height G b k) := by
  have hu := h.h_pos u
  have hk := h.h_pos k
  have p := h.edge_nn _ eg
  by_cases d : Disjoint ({u,z} : Finset V) {k,y}
  · have ky : k ≠ y := by rintro rfl; simpa using h.graph _ eg
    have kn := disjoint_right.mp d (mem_insert_self _ _)
    have yn := disjoint_right.mp d (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert,mem_singleton,not_or] at kn yn
    have four := h.four ne (Ne.symm kn.1) (Ne.symm yn.1) (Ne.symm kn.2) (Ne.symm yn.2) ky
    rw [h.same s uh kh,zero_mul,add_zero] at four
    have cu := h.cross_part s uh xh xy
    have ck := h.cross_part s kh xh xy
    have pu := mul_le_mul (C_le G b u z) ck (mul_nonneg (h.C_nn _ _) (h.h_nn _)) hu.le
    have pk := mul_le_mul cu (le_C G b z k) (h.C_nn _ _) (by positivity)
    have ub : ({u,z} : Finset V) ∪ {k,y} = {u,z,k,y} := by ext; simp; tauto
    rw [freq,edge_mass h.graph eg d,ub,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ p
    apply (mul_le_mul_of_nonneg_left xa (h.ratio_nn _)).trans
    linarith [mul_le_mul_of_nonneg_right four (h.h_nn x)]
  have f : freq G b {u,z} {k,y} = 0 := by
    obtain ⟨t,ta,te⟩ := not_disjoint_iff.mp d
    unfold freq
    exact sum_eq_zero fun _ e => (fresh (mem_filter.mp e).1 ta te (mem_filter.mp e).2).elim
  rw [f,zero_mul]
  positivity

noncomputable def boundaryEdges (G : Edges V) (H A : Finset V) : Edges V := by
  classical
  exact G.filter (Bridge G H A)

theorem Model.front_sum (h : Model G b K) (s : Split G H) (sub : A ⊆ H)
    (hi : ∀ x ∈ A, a ≤ height G b x) (ha : 2 < a) (ua : u ∈ A)
    {φ : Finset V → ℝ}
    (cost : ∀ k ∈ H, k ∉ A → ∀ y ∈ front G A, ({k,y} : Finset V) ∈ G →
      4 * b {k,y} * height G b k ≤ φ {k,y}) :
    a ≤ ∑ e ∈ boundaryEdges G H A, φ e := by
  classical
  have p := h.h_pos u
  obtain ⟨z,eq⟩ := attain G b u
  have nz := h.beyond s sub hi ha ua eq
  have ne : u ≠ z := by
    rintro rfl
    rw [h.diag] at eq
    exact p.ne eq
  let F := G.filter (Bridge G H A)
  have hit : C G b u z ≤ ∑ e ∈ F, freq G b {u,z} e := by
    apply finite_budget
    · exact fun _ m => h.wt_nn (state_ens m)
    intro M m
    obtain ⟨e,em,be⟩ := h.hit s sub ua nz m
    exact ⟨e,mem_filter.mpr ⟨state_sub m em,be⟩,em⟩
  apply le_of_mul_le_mul_left _ p
  rw [← eq]
  apply (mul_le_mul_of_nonneg_right hit (by linarith : 0 ≤ a)).trans
  rw [sum_mul,mul_sum,eq]
  apply sum_le_sum
  intro e he
  obtain ⟨eg,k,kh,kn,y,yf,rfl⟩ := mem_filter.mp he
  obtain ⟨x,xa,xy⟩ := mem_front.mp yf
  apply (h.bridge_count s (sub ua) kh (sub xa) xy eg ne (hi _ xa)).trans
  linarith [mul_le_mul_of_nonneg_left (cost _ kh kn _ yf eg) (h.h_pos u).le]

theorem Model.descent (h : Model G b K) (s : Split G H) (sub : A ⊆ H)
    (hi : ∀ x ∈ A, a ≤ height G b x) (ha : 2 < a) (ua : u ∈ A)
    (lo : ∀ k ∈ H, k ∉ A → height G b k ≤ l) (hl : 0 ≤ l) :
    a ≤ 4 * #G * K * l := by
  classical
  have kp := h.pos
  apply le_trans (b := ∑ _ ∈ boundaryEdges G H A, 4 * K * l)
  · apply h.front_sum s sub hi ha ua
    intro k kh kn y _ eg
    have := h.h_nn k
    have := h.edge_nn _ eg
    gcongr
    · exact h.upper _ eg
    exact lo _ kh kn
  rw [sum_const,nsmul_eq_mul]
  have card : #(boundaryEdges G H A) ≤ #G := card_le_card (filter_subset _ _)
  rw [show 4 * (#G : ℝ) * K * l = #G * (4 * K * l) by ring]
  gcongr

end MatchingRatio
