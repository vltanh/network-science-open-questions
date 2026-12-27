module

public import MatchingRatio.Layers

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {r : ℕ} {f : V → ℕ} {m P : ℝ}

noncomputable def scale (G : Edges V) (K : ℝ) :=
  1 + #G * (3*K^2*(Fintype.card V : ℝ)^10 + 2*K)

omit [DecidableEq V] in
theorem Model.scale_bound (h : Model G b K) :
    1 + #G * K ≤ scale G K := by
  have kp := h.pos
  unfold scale
  gcongr
  linarith [show 0 ≤ 3*K^2*(Fintype.card V : ℝ)^10 by positivity]

omit [DecidableEq V] in
theorem Model.scale_gt (h : Model G b K) (x : V) : 1 < scale G K := by
  classical
  obtain ⟨M,a⟩ : (states G ∅).Nonempty := by
    by_contra! no
    have p := h.perfect
    simp [Z,no] at p
  have nx : ¬free M x := by simp [state_free a]
  unfold free at nx
  push Not at nx
  obtain ⟨e,me,_⟩ := nx
  have c := card_pos.mpr (show G.Nonempty from ⟨e,state_sub a me⟩)
  have kp := h.pos
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h.scale_bound

/-- Integer heights preserving a multiplicative gap at each active threshold. -/
structure Separated (G : Edges V) (b : Finset V → ℝ) (f : V → ℕ) (r : ℕ) (m P : ℝ) :
    Prop where
  lim : ∀ x, f x ≤ r
  low : ∀ v x, f v + f x < r → height G b v * height G b x * P ≤ m
  cut : ∀ i < r, ∃ t : ℝ, m ≤ t ∧
    (∀ v x, f v + f x ≤ r+i → height G b v * height G b x ≤ t) ∧
    (∀ v x, r+i < f v + f x → t * P ≤ height G b v * height G b x)

theorem Model.layer_bound (h : Model G b K) (ne : u ≠ z) (mt : ∀ x, height G b x ≤ m)
    (sep : Separated G b f r m (scale G K)) (i : ℕ) (hi : i < r) :
    (gain G b {u,z} (upperSet G f r i) - gain G b {u,z} (lowerSet G f i)) * scale G K <
      m * scale G K := by
  have hp := h.scale_gt u
  have mp := (h.h_pos u).trans_le (mt u)
  obtain ⟨t,tm,small,large⟩ := sep.cut i hi
  have tp := mp.trans_le tm
  have a := h.low (F := lowerSet G f i) ne (filter_subset _ _) mp.le (zero_le_one.trans hp.le) (by
    intro v x e
    obtain ⟨eg,sc⟩ := mem_filter.mp e
    rw [score_pair h.graph eg] at sc
    exact sep.low _ _ (sc.trans_lt hi))

  have g : Gap G b (upperSet G f r i) (t * scale G K) t m := by
    refine ⟨⟨filter_subset _ _,mul_pos tp (zero_lt_one.trans hp),?_⟩,tm,
      le_mul_of_one_le_right tp.le hp.le,mt,?_⟩
    · intro v x e
      obtain ⟨eg,sc⟩ := mem_filter.mp e
      rw [score_pair h.graph eg] at sc
      exact large _ _ sc
    intro v x eg en
    refine small _ _ (le_of_not_gt fun z => en (mem_filter.mpr ⟨eg,?_⟩))
    rwa [score_pair h.graph eg]
  have d := h.high ne g
  have c : gain G b {u,z} (upperSet G f r i) * scale G K ≤
      #G * (3 * K^2 * (Fintype.card V : ℝ)^10 * m) := by
    apply le_of_mul_le_mul_right _ tp
    linarith
  rw [sub_mul]
  conv_rhs => unfold scale
  linarith

theorem Model.obstruction (h : Model G b K) (ne : u ≠ z) (rpos : 0 < r)
    (top : ∀ x, height G b x ≤ C G b u z) (fu : f u = r) (fz : f z = r)
    (sep : Separated G b f r (C G b u z) (scale G K)) : False := by
  have nonempty : (range r).Nonempty := ⟨0,mem_range.mpr rpos⟩
  have lt := sum_lt_sum_of_nonempty nonempty (fun i hi =>
    h.layer_bound ne top sep i (mem_range.mp hi))
  rw [← sum_mul,h.layer_sum sep.lim fu fz ne,sum_const,card_range,nsmul_eq_mul] at lt
  linarith

theorem Model.height_lower (h : Model G b K) (x : V) :
    1 ≤ height G b x * scale G K := by
  classical
  let I := G.filter (fun e => x ∈ e)
  have xn := h.h_pos x
  have kp := h.pos
  have cover : ∀ M ∈ states G ∅, ∃ e ∈ I, e ∈ M := by
    intro M a
    have nx : ¬free M x := by simp [state_free a]
    unfold free at nx
    push Not at nx
    obtain ⟨e,me,xe⟩ := nx
    exact ⟨e,mem_filter.mpr ⟨state_sub a me,xe⟩,me⟩
  calc
    1 = ratio G b ∅ := h.unit.symm
    _ ≤ ∑ e ∈ I, freq G b ∅ e :=
      finite_budget (Q := fun e M => e ∈ M) (fun _ m => h.wt_nn (state_ens m)) cover
    _ ≤ ∑ _ ∈ I, K * height G b x := by
      apply sum_le_sum
      intro e ie
      obtain ⟨he,xe⟩ := mem_filter.mp ie
      rw [freq,edge_mass h.graph he (disjoint_empty_left _),empty_union]
      refine mul_le_mul (h.upper _ he) ?_ (h.ratio_nn _) kp.le
      obtain ⟨v,w,_,rfl⟩ := card_eq_two.mp (h.graph e he)
      simp only [mem_insert,mem_singleton] at xe
      rcases xe with rfl|rfl
      · exact C_le _ _ x w
      exact le_C _ _ v x
    _ ≤ #G * (K * height G b x) := by
      rw [sum_const,nsmul_eq_mul]
      have sub : I ⊆ G := filter_subset _ _
      gcongr
    _ = height G b x * (#G * K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans h.scale_bound) xn.le

end MatchingRatio
