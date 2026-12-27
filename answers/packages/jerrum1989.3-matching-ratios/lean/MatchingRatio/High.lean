module

public import MatchingRatio.External
public import MatchingRatio.Low

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

def better (F : Edges V) (p : Edges V × Edges V) : Prop :=
  #(p.2 ∩ F) < #(p.1 ∩ F)

noncomputable def wins (G : Edges V) (A : Finset V) (F : Edges V) : Finset (Edges V × Edges V) := by
  classical
  exact (both G ∅ A).filter (better F)

theorem Model.wins_bound (h : Model G b K) (A : Finset V) (F : Edges V) :
    gain G b A F ≤ #G * ∑ p ∈ wins G A F, pair G b p := by
  classical
  rw [h.gain_eq]
  unfold wins
  rw [sum_filter,mul_sum]
  refine sum_le_sum ?_
  intro p hp
  have pn := h.pair_nn hp
  split
  · have a := state_sub (mem_product.mp hp).1
    have k : (#(p.1 ∩ F) : ℝ) ≤ #G :=
      by exact_mod_cast card_le_card (inter_subset_left.trans a)
    rw [mul_comm (#G : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) #(p.2 ∩ F)]) pn
  · rename_i no
    have k := le_of_not_gt (show ¬ #(p.1 ∩ F) > #(p.2 ∩ F) from no)
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos pn (sub_nonpos.mpr (by exact_mod_cast k))

variable [Fintype V] {i j : V} {F : Edges V} {a t m : ℝ}

open scoped Classical in
theorem Model.cost_bound (h : Model G b K) (ne : u ≠ z)
    (g : Gap G b F a t m) (ok : Good G F {u,z} x y i j) :
    (∑ p ∈ wins G {u,z} F with Witness {u,z} x y i j p, pair G b p) * a ≤
      3 * K^2 * (Fintype.card V : ℝ)^6 * m * t := by
  have c := h.witness_cost {u,z} x y i j
  have v := h.local_bound g.toStrong ok.joined
  have r := h.outer_bound ne g ok
  let D := markedSet {u,z} x y i j \ {x,y}
  have ap := g.pos
  calc
    _ ≤ (∑ p ∈ both G ∅ {u,z} with Witness {u,z} x y i j p, pair G b p) * a := by
      refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_ ?_) ap.le
      · intro p hp
        obtain ⟨h1,h2⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
      exact fun _ hp _ => h.pair_nn (mem_filter.mp hp).1
    _ ≤ K^2 * (C G b x y * ratio G b D) * a := mul_le_mul_of_nonneg_right c ap.le
    _ = K^2 * ((C G b x y * a) * ratio G b D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (h.ratio_nn D)) (sq_nonneg _)
    _ = K^2 * (Fintype.card V : ℝ)^3 *
        (ratio G b D * (height G b x * height G b y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left r (by positivity)
    _ = _ := by ring

theorem Model.high (h : Model G b K) (ne : u ≠ z) (g : Gap G b F a t m) :
    gain G b {u,z} F * a ≤
      #G * (3 * K^2 * (Fintype.card V : ℝ)^10 * m * t) := by
  classical
  let I := univ.filter (fun z' : V × V × V × V =>
    Good G F {u,z} z'.1 z'.2.1 z'.2.2.1 z'.2.2.2)
  let Q (t : V × V × V × V) := Witness {u,z} t.1 t.2.1 t.2.2.1 t.2.2.2
  have budget := finite_budget (A := wins G {u,z} F) (f := pair G b) (I := I) (Q := Q)
    (fun _ w => h.pair_nn (mem_filter.mp w).1)
  have hit : ∀ p ∈ wins G {u,z} F, ∃ t ∈ I, Q t p := by
    intro p hp
    obtain ⟨u0,lt⟩ := mem_filter.mp hp
    obtain ⟨m0,n⟩ := mem_product.mp u0
    obtain ⟨x,y,i,j,w,r⟩ := witness h.graph g.sub m0 n lt
    exact ⟨(x,y,i,j),mem_filter.mpr ⟨mem_univ _,w⟩,r⟩
  apply (mul_le_mul_of_nonneg_right (h.wins_bound {u,z} F) (g.pos.le)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_right (budget hit) (g.pos.le)).trans
  rw [sum_mul]
  have mp := (h.h_pos u).trans_le (g.top _)
  have tp := mp.trans_le g.tm
  calc
    _ ≤ ∑ _ ∈ I, 3*K^2*(Fintype.card V : ℝ)^6*m*t :=
      sum_le_sum fun r w => h.cost_bound ne g (mem_filter.mp w).2
    _ = (#I : ℝ) * (3*K^2*(Fintype.card V : ℝ)^6*m*t) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ)^4 * (3*K^2*(Fintype.card V : ℝ)^6*m*t) := by
      have num : #I ≤ Fintype.card V ^ 4 := by
        simpa [Fintype.card_prod,pow_succ,mul_assoc] using card_le_univ I
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by positivity)
    _ = _ := by ring

end MatchingRatio
