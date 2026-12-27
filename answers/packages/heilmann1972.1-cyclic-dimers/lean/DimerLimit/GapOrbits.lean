module

public import DimerLimit.GapOrbitStep

@[expose] public section

open Finset

namespace DimerLimit.Gap

variable {V : Type*} [DecidableEq V] {G : Edges V} {b : Finset V → ℝ}
    {r : V} {K B T : ℝ} {n q : ℕ}

def tally (c : V → Fin q) (S : Finset V) : ℕ := #S * 2 ^ #(S.image c)

omit [DecidableEq V] in
theorem tally_step {S U : Finset V} {c : V → Fin q} (sub : U ⊆ S)
    (step : #(U.image c) < #(S.image c) ∨ 2 * #U ≤ #S) :
    2 * tally c U ≤ tally c S := by
  unfold tally
  rcases step with a|a
  · calc
      _ = #U * 2 ^ (#(U.image c)+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul (card_le_card sub) (Nat.pow_le_pow_right (by decide) a)
  · rw [← mul_assoc]
    exact Nat.mul_le_mul a (Nat.pow_le_pow_right (by decide)
      (card_le_card (image_subset_image sub)))

variable [Fintype V]

theorem halo_step (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (hT : 1 ≤ T)
    (mon : ∀ v, 1 ≤ T * vacancy G b v)
    (odd : ∀ S : Finset V, 3 ≤ #S → #S % 2 = 1 →
      T + 1 ≤ T * ((#S : ℝ) - 2 * (∑ e ∈ inside G S, marginal G b e)))
    (big : 2*T ≤ (n : ℝ)) (c : V → Fin q)
    (sym : ∀ u v, c u = c v → ∃ π : V ↪ V, π u = v ∧ (∀ e ∈ G, e.map π ∈ G) ∧
      ∀ e ∈ G, b (e.map π) = b e)
    (hk : 1 ≤ K) (bt : (2*T)*(2*T) ≤ B) (bdef : B = 64*T^4*(n : ℝ)^3)
    (few : #(halo G b r K) < n) (many : 2 ≤ #(halo G b r (K*B^3))) :
    2 * tally c (halo G b r (K*B^3)) ≤ tally c (halo G b r K) := by
  have pt : 1 ≤ 2*T := by linarith
  have d := (le_mul_of_one_le_right (by linarith : 0 ≤ 2*T) pt).trans bt
  have bb := pt.trans d
  have pk := zero_lt_one.trans_le hk
  have pb := zero_lt_one.trans_le bb
  have a (v : V) {L : ℝ} (p : 0 < L) : halo G b v (L*B) ⊆ halo G b v L :=
    shrink hb p.le bb
  let L := K * B
  let H := L * B
  have pl : 0 < L := mul_pos pk pb
  have ph : 0 < H := mul_pos pl pb
  have eq : K*B^3 = H*B := by unfold H L; ring
  rw [eq] at many ⊢
  have down : #(halo G b r H) < #(halo G b r L) :=
    star_decrease g hb hT mon odd big (subset_univ _) (one_le_mul_of_one_le_of_one_le hk bb)
      bdef ((card_le_card (a r pk)).trans few.le) (many.trans (card_le_card (a r ph)))
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card down
  have sub := (a r ph).trans ((a r pl).trans (a r pk))
  apply tally_step sub
  by_cases hit : c x ∈ (halo G b r (H*B)).image c
  · right
    obtain ⟨y,hy,cy⟩ := mem_image.mp hit
    obtain ⟨π,rfl,s,w⟩ := sym y x cy
    have dis := halo_apart g hb hT mon ph bt π (map_joint π s w) hy out
    have sub' : (halo G b r (H*B)).map π ⊆ halo G b r K := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
      have j := halo_move g hb hT mon ph d π (map_joint π s w) hy hv
      exact halo_relay g hb hT mon pk d hx ((a (π y) pl) j)
    have count := card_le_card (union_subset sub sub')
    rw [card_union_of_disjoint dis,card_map] at count
    rwa [two_mul]
  · left
    apply card_lt_card
    exact ssubset_of_subset_of_ne (image_subset_image sub) fun h =>
      hit (h.symm ▸ mem_image_of_mem c ((a r pk) hx))

theorem orbit_bound {V : Type*} [DecidableEq V] [Fintype V]
    {G : Edges V} {b : Finset V → ℝ} {T : ℝ} {n q k : ℕ}
    (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (hT : 1 ≤ T)
    (mon : ∀ v, 1 ≤ T * vacancy G b v)
    (odd : ∀ S : Finset V, 3 ≤ #S → #S % 2 = 1 →
      T + 1 ≤ T * ((#S : ℝ) - 2 * (∑ e ∈ inside G S, marginal G b e)))
    (big : 2*T ≤ (n : ℝ)) (c : V → Fin q)
    (sym : ∀ u v, c u = c v → ∃ π : V ↪ V, π u = v ∧ (∀ e ∈ G, e.map π ∈ G) ∧
      ∀ e ∈ G, b (e.map π) = b e)
    (wide : n ≤ 2^k) :
    ∀ u v, u ≠ v → 1 < 4*T^2*(n : ℝ)^2*(64*T^4*(n : ℝ)^3)^(3*(q+k)) * joint G b u v := by
  intro u v ne
  let K := 4*T^2*(n : ℝ)^2
  let B := 64*T^4*(n : ℝ)^3
  have hn : 1 ≤ (n : ℝ) := by linarith
  have tn := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT (n := 2))
    (one_le_pow₀ hn (n := 2))
  have hk : 1 ≤ K := by unfold K; linarith only [tn]
  have bt : (2*T)*(2*T) ≤ B := by
    have aux := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT (n := 2))
      (one_le_pow₀ hn (n := 3))
    unfold B
    linarith only [mul_le_mul_of_nonneg_left aux (sq_nonneg T),sq_nonneg T]
  have bb : 1 ≤ B := (one_le_mul_of_one_le_of_one_le
    (by linarith : 1 ≤ 2*T) (by linarith : 1 ≤ 2*T)).trans bt
  let S := fun i : ℕ => halo G b u (K*B^(3*i))
  have mono {i j : ℕ} (ij : i ≤ j) : S j ⊆ S i :=
    halo_mono hb (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bb (by omega))
      (zero_lt_one.trans_le hk).le)
  have few : #(S 0) < n := by
    simp only [S,mul_zero,pow_zero,mul_one]
    exact star_size g hb hT mon big univ u
  by_contra! fail
  have many : 2 ≤ #(S (q+k)) :=
    one_lt_card.mpr ⟨u,mem_halo.mpr (Or.inl rfl),v,mem_halo.mpr (Or.inr fail),ne⟩
  have grow (i : ℕ) (hi : i ≤ q+k) : 2^i * tally c (S i) ≤ tally c (S 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : 2 * tally c (S (i+1)) ≤ tally c (S i) := by
        have m := many.trans (card_le_card (mono hi))
        simp only [S,mul_add,mul_one,pow_add,← mul_assoc] at m ⊢
        exact halo_step g hb hT mon odd big c sym
          (one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ bb)) bt rfl
          ((card_le_card (mono (Nat.zero_le i))).trans_lt few) m
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ step).trans (ih (by omega))
  have start : tally c (S 0) < 2^(q+k) := by
    have cap : #((S 0).image c) ≤ q := by simpa using card_le_univ ((S 0).image c)
    unfold tally
    rw [add_comm,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (few.trans_le wide)
      (Nat.pow_le_pow_right (by decide) cap) (by positivity)
  have pos : 1 ≤ tally c (S (q+k)) := by
    unfold tally
    exact Nat.succ_le_of_lt (mul_pos (by omega) (by positivity))
  exact start.not_ge ((Nat.le_mul_of_pos_right _ pos).trans (grow _ le_rfl))

end DimerLimit.Gap
