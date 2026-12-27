module

public import DimerLimit.GapMass

public section

open Finset

namespace DimerLimit.Gap

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S C : Finset V} {b : Finset V → ℝ}
    {u v w x y z : V} {e f : Finset V} {a R : ℝ}

theorem erase_price (hb : ∀ e ∈ G, 0 ≤ b e) (he : e ∈ crossing G S z)
    {A : Finset (Edges V)} (good : ∀ M ∈ A, M ∈ ensemble G ∧ free M u ∧ e ∈ M) :
    ∑ M ∈ A, wt G b M ≤ b e * joint G b u z := by
  obtain ⟨eg,ez,_⟩ := mem_crossing.mp he
  unfold joint
  rw [← wt_prob,mul_sum]
  apply push_sum (fun M => M.erase e)
  · intro M hm
    obtain ⟨p,r,f⟩ := good M hm
    exact mem_event.mpr ⟨mem_ensemble.mp (erase_good p e),free_subset r (erase_subset _ _),
      free_erase (mem_ensemble.mp p).2 f ez⟩
  · intro M hm N hn eq
    exact erase_inj (good M hm).2.2 (good N hn).2.2 eq
  · exact fun M hm => (wt_erase (good M hm).2.2 _ _).le
  · exact fun M hm => mul_nonneg (hb _ eg) (wt_nonneg hb (from_event hm))

theorem one_delete (hb : ∀ e ∈ G, 0 ≤ b e) (pa : 0 ≤ a)
    (out : ∑ e ∈ crossing G S z, b e ≤ R) (tiny : joint G b u z ≤ a) :
    prob G b (fun M => free M u ∧ free (inside M S) z) ≤ (1 + R) * a := by
  classical
  let A := event G (fun M => free M u ∧ free (inside M S) z)
  have p (M) (h : M ∈ A) := wt_nonneg hb (from_event h)
  have cover (M) (h : M ∈ A) : free M z ∨ ∃ e ∈ crossing G S z, e ∈ M := by
    by_cases f : free M z
    · exact Or.inl f
    right
    obtain ⟨⟨sub,_⟩,_,openz⟩ := mem_event.mp h
    unfold free at f
    push Not at f
    obtain ⟨e,em,ze⟩ := f
    exact ⟨e,mem_crossing.mpr ⟨sub em,ze,fun a => openz _ (mem_inside.mpr ⟨em,a⟩) ze⟩,em⟩
  have direct : ∑ M ∈ A with free M z, wt G b M ≤ joint G b u z := by
    unfold joint
    rw [← wt_prob]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun M hm _ => wt_nonneg hb (from_event hm)
    intro M hm
    obtain ⟨h,f⟩ := mem_filter.mp hm
    exact mem_event.mpr ⟨(mem_event.mp h).1,(mem_event.mp h).2.1,f⟩
  have price (e) (he : e ∈ crossing G S z) :
      ∑ M ∈ A with e ∈ M, wt G b M ≤ b e * a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left tiny (hb e (mem_crossing.mp he).1))
    apply erase_price hb he
    intro M hm
    obtain ⟨h,f⟩ := mem_filter.mp hm
    exact ⟨from_event h,(mem_event.mp h).2.1,f⟩
  rw [← wt_prob]
  apply (split_budget (P := fun M => free M z) (Q := fun e M => e ∈ M) p cover).trans
  apply le_trans (add_le_add (direct.trans tiny) (sum_le_sum price))
  rw [← sum_mul,add_mul,one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right out pa) _

theorem isolation_cost (hb : ∀ e ∈ G, 0 ≤ b e) (pa : 0 ≤ a) (pr : 0 ≤ R)
    (out : ∀ z ∈ S, ∑ e ∈ crossing G S z, b e ≤ R)
    (tiny : ∀ z ∈ S.erase u, joint G b u z ≤ a) :
    vacancy G b u ≤ prob G b (isolated S u) + (#S : ℝ) * ((1+R) * a) := by
  classical
  let A := event G (fun M => free M u)
  have p (M) (h : M ∈ A) := wt_nonneg hb (from_event h)
  have cover (M) (h : M ∈ A) :
      isolated S u M ∨ ∃ z ∈ S.erase u, free (inside M S) z := by
    by_cases ex : ∃ z ∈ S.erase u, free (inside M S) z
    · exact Or.inr ex
    exact Or.inl ⟨(mem_event.mp h).2,fun z hz f => ex ⟨z,hz,f⟩⟩
  have direct : ∑ M ∈ A with isolated S u M, wt G b M ≤ prob G b (isolated S u) := by
    rw [← wt_prob]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun M hm _ => wt_nonneg hb (from_event hm)
    intro M h
    obtain ⟨hm,iso⟩ := mem_filter.mp h
    exact mem_event.mpr ⟨(mem_event.mp hm).1,iso⟩
  have price (z) (hz : z ∈ S.erase u) :
      ∑ M ∈ A with free (inside M S) z, wt G b M ≤ (1+R) * a := by
    apply le_trans _ (one_delete hb pa (out z (mem_erase.mp hz).2) (tiny z hz))
    rw [← wt_prob]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun M hm _ => wt_nonneg hb (from_event hm)
    intro M h
    obtain ⟨hm,f⟩ := mem_filter.mp h
    exact mem_event.mpr ⟨(mem_event.mp hm).1,(mem_event.mp hm).2,f⟩
  unfold vacancy
  rw [← wt_prob]
  apply (split_budget (P := isolated S u) (Q := fun z M => free (inside M S) z) p cover).trans
  apply add_le_add direct
  apply le_trans (sum_le_sum price)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset u S)) (by positivity)

end DimerLimit.Gap
