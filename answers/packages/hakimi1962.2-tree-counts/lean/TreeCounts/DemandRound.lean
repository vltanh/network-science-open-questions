module

public import TreeCounts.SlotsRound

@[expose] public section

open Finset
open scoped Classical

namespace TreeCounts.Graph.Slots

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x : E → ℝ}
  {b : V → ℕ} {e : E} {v : V}

variable {N : Finset (Labels b E)}

noncomputable def select (N : Finset (Labels b E)) : Finset E :=
  univ.filter fun e => pair e ∉ N

omit [Fintype V] in
lemma selected (N : Finset (Labels b E)) (e : E) :
    mark (select N) e = 1 - mark N (pair e) := by
  by_cases h : pair e ∈ N <;> simp [mark,select,h]

lemma load (m : (lift G b).Matching (mass G x b) N) (e : E) (i : Bool) (v : V) :
    (∑ s : Place b, if s.1 = v then mark N (link e i s) else 0) =
      if owner G e i = v then mark (select N) e else 0 := by
  have hs (s : Place b) (he : link e i s ∈ N) : owner G e i = s.1 := by
    have h := m.positive _ he
    change 0 < arc G x b e i s at h
    by_contra hn
    simp [arc,hn] at h
  have hu : (∑ s, mark N (link e i s)) = mark (select N) e := by
    have ht := m.mark_degree (port e i)
    rw [port_sum] at ht
    rw [selected]
    linarith
  rw [← hu]
  conv_rhs => arg 3; rw [← sum_const_zero (s := (univ : Finset (Place b))) (M := ℝ)]
  rw [← sum_ite_irrel]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : link e i s ∈ N
  · rw [hs _ he]
  simp [mark,he]

lemma selected_degree (h : G.Demands x b) (m : (lift G b).Matching (mass G x b) N) (v : V) :
    (∑ e ∈ G.star v, mark (select N) e) = b v := by
  have he (e : E) :
      (∑ s : Place b, ∑ i, if s.1 = v then mark N (link e i s) else 0) =
        if G.hits v e then mark (select N) e else 0 := by
    rw [sum_comm]
    simp only [load m,owners h.loopless]
  rw [star,sum_filter]
  simp only [← he]
  rw [sum_comm]
  have hs (s : Place b) : ∑ e, ∑ i, mark N (link e i s) = 1 := by
    simpa only [slot_sum] using m.mark_degree (slot s)
  simp only [sum_ite_irrel,sum_const_zero,hs,Fintype.sum_sigma]
  change (∑ x : V, ∑ _ : Fin (b x), if x = v then (1:ℝ) else 0) = _
  simp only [sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,↓reduceIte]

def price (b : V → ℕ) (w : E → ℝ) : Labels b E → ℝ :=
  Sum.elim w (fun _ => 0)

lemma price_sum (Y : Labels b E → ℝ) (w : E → ℝ) :
    weight (price b w) Y = ∑ e, w e * Y (pair e) := by
  simp [weight,price,Fintype.sum_sum_type,pair]

end Slots

open Slots

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x : E → ℝ}
  {b : V → ℕ} {e : E} {v : V}

/-- Exact degree rounding with a linear objective. Every nontrivial
cut must have total distance to the nearer endpoint at least one. -/
theorem Demands.round (h : G.Demands x b) (w : E → ℝ) :
    ∃ M : Finset E, (∀ v, ∑ e ∈ G.star v, mark M e = b v) ∧
      weight w (mark M) ≤ weight w x := by
  obtain ⟨N,m,c⟩ := (Slots.fractional h).integral (price b w)
  refine ⟨select N,selected_degree h m,?_⟩
  rw [← mark_weight,price_sum,price_sum] at c
  simp only [pair,mass,Sum.elim_inl,mul_sub,mul_one,sum_sub_distrib] at c
  simp only [weight,selected,pair,mul_sub,mul_one,sum_sub_distrib]
  linarith

end TreeCounts.Graph
