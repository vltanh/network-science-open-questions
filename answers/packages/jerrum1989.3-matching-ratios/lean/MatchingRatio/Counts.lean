module

public import MatchingRatio.Swap

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

omit [DecidableEq V] in
theorem Model.pos (h : Model G b K) : 0 < K := zero_lt_one.trans_le h.one

omit [DecidableEq V] in
theorem Model.edge_nn (h : Model G b K) : ∀ e ∈ G, 0 ≤ b e :=
  fun e he => zero_le_one.trans (h.lower e he)

omit [DecidableEq V] in
theorem Model.wt_nn (h : Model G b K) (m : M ∈ ensemble G) : 0 ≤ wt G b M :=
  div_nonneg (mass_nonneg h.edge_nn (mem_ensemble.mp m).1) h.perfect.le

omit [DecidableEq V] in
theorem Model.ratio_nn (h : Model G b K) (A : Finset V) : 0 ≤ ratio G b A :=
  sum_nonneg fun _ m => h.wt_nn (mem_states.mp m).1

omit [DecidableEq V] in
theorem ratio_eq (G : Edges V) (b : Finset V → ℝ) (A : Finset V) :
    ratio G b A = Z G b A / Z G b ∅ := by simp only [ratio,wt,Z,sum_div]

omit [DecidableEq V] in
theorem Model.unit (h : Model G b K) : ratio G b ∅ = 1 := by
  rw [ratio_eq,div_self h.perfect.ne']

theorem C_symm (G : Edges V) (b : Finset V → ℝ) (u v : V) :
    C G b u v = C G b v u := by unfold C; rw [pair_comm]

theorem Model.C_nn (h : Model G b K) (u v : V) : 0 ≤ C G b u v := h.ratio_nn _

omit [DecidableEq V] in
theorem state_ens (m : M ∈ states G A) : M ∈ ensemble G := (mem_states.mp m).1

omit [DecidableEq V] in
theorem state_sub (m : M ∈ states G A) : M ⊆ G := (mem_ensemble.mp (state_ens m)).1

omit [DecidableEq V] in
theorem state_mat (m : M ∈ states G A) : Matching M := (mem_ensemble.mp (state_ens m)).2

omit [DecidableEq V] in
theorem state_free (m : M ∈ states G A) (u : V) : free M u ↔ u ∈ A := (mem_states.mp m).2 u

noncomputable def pair (G : Edges V) (b : Finset V → ℝ) (p : Edges V × Edges V) :=
  wt G b p.1 * wt G b p.2

noncomputable def both (G : Edges V) (A B : Finset V) := states G A ×ˢ states G B

omit [DecidableEq V] in
theorem Model.pair_nn (h : Model G b K) {p : Edges V × Edges V} (m : p ∈ both G A B) :
    0 ≤ pair G b p :=
  mul_nonneg (h.wt_nn (state_ens (mem_product.mp m).1)) (h.wt_nn (state_ens (mem_product.mp m).2))

omit [DecidableEq V] in
theorem rect (G : Edges V) (b : Finset V → ℝ) (A B : Finset V) :
    ∑ p ∈ both G A B, pair G b p = ratio G b A * ratio G b B := by
  simp [both,sum_product,ratio,pair,sum_mul_sum]

theorem turn_mass (G : Edges V) (b : Finset V → ℝ) (S : Finset V) (M N : Edges V) :
    pair G b (exchange S M N, exchange S N M) = pair G b (M,N) := by
  simp only [pair,wt,div_mul_div_comm,exchange_mass]

theorem erase_state (m : M ∈ states G A) (he : E ∈ M) : M.erase E ∈ states G (A ∪ E) := by
  have s := erase_subset E M
  refine mem_states.mpr ⟨mem_ensemble.mpr ⟨s.trans (state_sub m), (state_mat m).subset s⟩,?_⟩
  intro x
  rw [mem_union,← state_free m]
  constructor
  · intro a
    by_cases h : x ∈ E
    · exact .inr h
    left
    intro e em xe
    exact a e (mem_erase.mpr ⟨fun eq => h (eq ▸ xe),em⟩) xe
  · rintro (h|h)
    · exact fun e h' => h e (s h')
    exact free_erase (state_mat m) he h

theorem erase_wt (G : Edges V) (b : Finset V → ℝ) (he : E ∈ M) :
    wt G b M = b E * wt G b (M.erase E) := by
  unfold wt mass
  rw [← mul_div_assoc,mul_prod_erase _ _ he]

theorem insert_state (m : M ∈ states G A) (he : ({u,v} : Finset V) ∈ G)
    (hu : u ∈ A) (hv : v ∈ A) :
    insert {u,v} M ∈ states G (A \ {u,v}) := by
  have p := insert_pair (state_mat m) ((state_free m _).mpr hu) ((state_free m _).mpr hv)
  refine mem_states.mpr ⟨mem_ensemble.mpr ⟨insert_subset he (state_sub m),p⟩,?_⟩
  intro x
  rw [mem_sdiff,← state_free m]
  simp only [free,forall_mem_insert]
  tauto

omit [DecidableEq V] in
theorem fresh (m : M ∈ states G A) (hu : u ∈ A) (ue : u ∈ E) : E ∉ M :=
  fun em => (state_free m _).mpr hu E em ue

theorem insert_wt (G : Edges V) (b : Finset V → ℝ) (he : E ∉ M) :
    wt G b (insert E M) = b E * wt G b M := by
  unfold wt mass
  rw [prod_insert he,mul_div_assoc]

theorem Model.add_edge (h : Model G b K) (he : ({u,v} : Finset V) ∈ G)
    (hu : u ∈ A) (hv : v ∈ A) : b {u,v} * ratio G b A ≤ ratio G b (A \ {u,v}) := by
  unfold ratio
  rw [mul_sum]
  apply push_sum (insert ({u,v} : Finset V)) (fun _ m => insert_state m he hu hv)
  · intro P mp Q mq eq
    simpa only [erase_insert (fresh mp hu (mem_insert_self _ _)),
      erase_insert (fresh mq hu (mem_insert_self _ _))] using
      congrArg (fun X : Edges V => X.erase {u,v}) eq
  · intro P m
    exact (insert_wt _ _ (fresh m hu (mem_insert_self _ _))).ge
  exact fun _ m => h.wt_nn (state_ens m)

theorem Model.adjacent (h : Model G b K) (he : ({u,v} : Finset V) ∈ G) :
    b {u,v} * C G b u v ≤ 1 := by
  simpa only [sdiff_self,bot_eq_empty,h.unit,C] using
    h.add_edge (A := {u,v}) he (by simp) (by simp)

end MatchingRatio
