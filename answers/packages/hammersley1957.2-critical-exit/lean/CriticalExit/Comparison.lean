module

public import CriticalExit.Moment

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit


namespace Medium
variable {V I : Type*} (G : Medium V I) {p q a w : ℝ} {M n : ℕ}
    {x : V} {U : Finset V} {s o : Finset I}

theorem mask_lower (hq : q ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ a) (hx : x ∈ U)
    (ho : o ⊆ s) :
    (a*q)^#(core G.edge o U x) ≤
      avg q s (fun b => a^#(core G.edge (o ∩ b) U x)) := by
  obtain ⟨t,ht,hts,_,hc⟩ := G.span_witness o hx
  let K := #(core G.edge o U x)
  have ha0 := zero_le_one.trans ha
  rw [mul_pow]
  calc
    _ ≤ a^K * q^#t := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.1 hq.2 (Nat.le_of_succ_le hts)) (pow_nonneg ha0 _)
    _ = avg q s (fun b => a^K * (if t ⊆ b then 1 else 0)) := by
      rw [avg_mul, ← retain q (Subset.trans ht ho), ← avg_prob]
      congr 1
      exact avg_congr fun b _ => by by_cases h : t ⊆ b <;> simp [h]
    _ ≤ _ := by
      refine avg_mono hq fun b _ => ?_
      split
      next hb =>
        rw [mul_one]
        refine pow_le_pow_right₀ ha (card_le_card (Subset.trans hc ?_))
        intro v hv
        have h := mem_filter.mp hv
        exact mem_filter.mpr ⟨h.1,h.2.mono (subset_inter ht hb) (Subset.refl U)⟩
      next => rw [mul_zero]; exact pow_nonneg ha0 _

theorem compare (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ha : 1 ≤ a) (hw : 1 ≤ w)
    (cap : ∀ u, #(G.layer u n) ≤ M)
    (localBound : ∀ s : Finset I, ∀ U : Finset V, ∀ x,
      avg (p*q) s (fun o => (w*a^((n+1)*M))^#(G.fresh n U x o)) ≤ w)
    (s : Finset I) (hx : x ∈ U) :
    avg p s (fun o => (a*q)^#(core G.edge o U x)) ≤ a^#(G.ball x n) * w := by
  have hl : p*q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hp.1 hq.1, (mul_le_mul_of_nonneg_right hp.2 hq.1).trans (by simpa using hq.2)⟩
  calc
    _ ≤ avg p s (fun o => avg q s (fun b => a^#(core G.edge (o ∩ b) U x))) :=
      avg_mono hp fun _ ho => G.mask_lower hq ha hx ho
    _ = avg (p*q) s (fun o => a^#(core G.edge o U x)) :=
      thin s p q (fun o => a^#(core G.edge o U x))
    _ ≤ _ := by
      have e := G.moment hl ha hw cap localBound s U {x} (singleton_subset_iff.mpr hx)
      simp only [singleton_reach, area, singleton_biUnion, card_singleton, pow_one] at e
      exact e.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha
        (card_le_card inter_subset_left)) (zero_le_one.trans hw))

lemma balls_mono (x : V) : Monotone (G.ball x) :=
  monotone_nat_of_le_succ (G.ball_grow x)

theorem escape_size (o : Finset I) (n : ℕ) {y : V}
    (hy : y ∈ G.layer x n) (h : Wet G.edge o (G.ball x n) x y) :
    n+1 < #(core G.edge o (G.ball x (n+1)) x) := by
  obtain ⟨_,_,_,hr,_⟩ := G.span_witness o (G.center x (n+1))
  have hy' := hr (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h.mono (Subset.refl _) (G.ball_grow x n)⟩)
  by_contra! hs
  exact (mem_sdiff.mp hy).2 (G.balls_mono x (by omega :
    #(core G.edge o (G.ball x (n+1)) x) - 1 ≤ n) hy')

theorem escape_bound (hp : p ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ a) (x : V) (n : ℕ) :
    a^(n+1)*(1-G.stay x p n) ≤
      avg p (G.incident (G.ball x n)) (fun o => a^#(core G.edge o (G.ball x (n+1)) x)) := by
  let A := fun o => ∀ y ∈ G.layer x n, ¬Wet G.edge o (G.ball x n) x y
  let s := G.incident (G.ball x n)
  have e : 1-G.stay x p n = prob p s (fun o => ¬ A o) := by
    exact sub_eq_of_eq_add ((prob_compl (s := s) (p := p) A).symm.trans (add_comm _ _))
  rw [e, ← avg_prob, ← avg_mul]
  refine avg_mono hp fun o _ => ?_
  split
  next h =>
    rw [mul_one]
    unfold A at h
    push Not at h
    obtain ⟨y,hy,hw⟩ := h
    exact pow_le_pow_right₀ ha (G.escape_size o _ hy hw).le
  next =>
    rw [mul_zero]
    exact pow_nonneg (zero_le_one.trans ha) _

end Medium
end CriticalExit
