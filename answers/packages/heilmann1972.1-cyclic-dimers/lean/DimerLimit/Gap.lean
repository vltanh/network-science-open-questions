module

public import DimerLimit.GapThreshold

public section

open Finset

namespace DimerLimit.Gap

theorem pair_bound {V : Type*} [DecidableEq V] {G : Edges V} {b : Finset V → ℝ} {T : ℝ}
    {n : ℕ} (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (hT : 1 ≤ T)
    (mon : ∀ v, 1 ≤ T * vacancy G b v)
    (odd : ∀ S : Finset V, 3 ≤ #S → #S % 2 = 1 →
      T + 1 ≤ T * ((#S : ℝ) - 2 * (∑ e ∈ inside G S, marginal G b e)))
    (big : 2*T ≤ (n : ℝ)) :
    (∀ u v, u ≠ v →
      1 < 4*T^2*(n : ℝ)^2*(64*T^4*(n : ℝ)^3)^n * joint G b u v) ∧
    (∀ u, (∑ e ∈ incident G u, b e) ≤ 4*T^2*(n : ℝ)^2*(64*T^4*(n : ℝ)^3)^n) := by
  let K := 4*T^2*(n : ℝ)^2
  let B := 64*T^4*(n : ℝ)^3
  have pt := zero_lt_one.trans_le hT
  have hn : 1 ≤ (n : ℝ) := by linarith
  have pn := zero_lt_one.trans_le hn
  have hk : 1 ≤ K := by
    have aux := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT (n := 2))
      (one_le_pow₀ hn (n := 2))
    unfold K
    linarith only [aux]
  have bb : 1 ≤ B := by
    have aux := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT (n := 4))
      (one_le_pow₀ hn (n := 3))
    unfold B
    linarith only [aux]
  have ok (i : ℕ) := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ bb (n := i))
  have lower (u v : V) (ne : u ≠ v) : 1 < K*B^n * joint G b u v := by
    let A := insert v (covered G)
    have carry : covered G ⊆ A := subset_insert _ _
    have bound (i : ℕ) (hi : i ≤ n) :
        #(near G b A u (K*B^i)) ≤ n-i+1 := by
      induction i with
      | zero =>
        rw [pow_zero,mul_one]
        have m : #(near G b A u K) < n := star_size g hb hT mon big A u
        omega
      | succ i ih =>
        have j := ih (by omega)
        rw [pow_succ,← mul_assoc]
        by_cases many : 2 ≤ #(near G b A u (K*B^i*B))
        · have size : #(near G b A u (K*B^i)) ≤ n := by
            by_cases a : i = 0
            · rw [a,pow_zero,mul_one]
              exact (star_size g hb hT mon big A u).le
            · omega
          have w := star_decrease g hb hT mon odd big carry (ok i) (B := B) rfl size many
          omega
        · omega
    have last := bound n le_rfl
    simp only [Nat.sub_self,zero_add] at last
    by_contra! fail
    exact ne (card_le_one.mp last u (mem_near.mpr (Or.inl rfl))
      v (mem_near.mpr (Or.inr ⟨mem_insert_self _ _,fail⟩)))
  refine ⟨lower,?_⟩
  intro u
  apply cost_sum hb (zero_le_one.trans (ok n)) (Subset.rfl : incident G u ⊆ incident G u)
  intro e he
  obtain ⟨eg,ue⟩ := mem_filter.mp he
  obtain ⟨v,ne,eq⟩ := neighbor g eg ue
  exact ⟨v,eq,(lower u v ne).le⟩

end DimerLimit.Gap
