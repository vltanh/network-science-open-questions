module

public import BalancedExchange.Unpool

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Fintype E]
  {p q : V → B} {a : V → ℝ} {w : V → V → ℝ} {c : Finset V → ℝ} {L : Finset (Finset V)}
  {U : Finset B} {n : ℕ} {r s : E → B} {z : V → E → ℝ} {k : E → E → ℝ}

omit [DecidableEq V] in
theorem align_support (r s : E → B) :
    ∃ (U : Finset B) (σ : Equiv.Perm B), #U ≤ Fintype.card E ∧
      (∀ e, r e ∈ U) ∧ ∀ e, σ (s e) ∈ U := by
  let h := min (Fintype.card E) (Fintype.card B)
  have room (x : E → B) : #(univ.image x) ≤ h :=
    le_min (card_image_le.trans (le_of_eq card_univ)) (card_le_univ _)
  obtain ⟨U, ur, hu⟩ := exists_superset_card_eq (room r) (min_le_right _ _)
  obtain ⟨W, ws, hw⟩ := exists_superset_card_eq (room s) (min_le_right _ _)
  let e : ↥W ≃ ↥U := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hu, hw])
  obtain ⟨σ, eq⟩ := extend_names (fun i : ↥W => (e i).val) (fun i => i.val)
    (by intro i j; simp) univ
  refine ⟨U, σ, hu.trans_le (min_le_left _ _), fun v => ur (mem_image_of_mem _ (mem_univ v)),
    fun v => ?_⟩
  let i : ↥W := ⟨s v, ws (mem_image_of_mem _ (mem_univ v))⟩
  change σ i.val ∈ U
  rw [← eq i (mem_univ i)]
  exact (e i).property

theorem total_edits (sr : ∀ e, r e ∈ U) (hp : Balanced (Sum.elim p r) n)
    (s : E → B) (hu : #U ≤ Fintype.card E)
    {t : V → Option {i : B // i ∉ U}} (bl : block t none = block (pool U q) none)
    (cap : edits (pool U p) t ≤ #(block (pool U p) none \ block (pool U q) none) * (n+1)) :
    edits (Sum.elim p r) (Sum.elim (unpool U t q) s) ≤ Fintype.card E * n^2 := by
  have cnt := count_blank hp sr
  have part := card_sdiff_add_card_inter (block (pool U p) none) (block (pool U q) none)
  have move := unpool_edits p bl
  have exc : edits r s ≤ Fintype.card E := card_le_univ _
  have bound : #(block (pool U p) none \ block (pool U q) none) + #U ≤ Fintype.card E * n := by
    have := Nat.mul_le_mul_right n hu
    omega
  rw [edit_sum, pow_two, ← Nat.mul_assoc]
  have lim := Nat.mul_le_mul_right n bound
  rw [Nat.add_mul] at lim
  rw [Nat.mul_add, Nat.mul_one] at cap
  omega

variable [DecidableEq E]

theorem pooled_target [Nonempty {i : B // i ∉ U}]
    (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 < c S) (rep : Represents w a L c)
    (hp : Balanced (Sum.elim p r) n) (hq : Balanced (Sum.elim q s) n)
    (sr : ∀ e, r e ∈ U) (ss : ∀ e, s e ∈ U) (hu : #U ≤ Fintype.card E)
    (stable : ∀ u v, (∀ e, p u ≠ r e) → (∀ e, p v ≠ r e) →
      cut (combined w z k) (Sum.elim p r) ≤
        cut (combined w z k) (exchange (Sum.elim p r) (.inl u) (.inl v))) :
    ∃ x, Balanced x n ∧ cut (combined w z k) x ≤ cut (combined w z k) (Sum.elim q s) ∧
      edits (Sum.elim p r) x ≤ Fintype.card E * n^2 := by
  have start := pool_equity lam pos rep hp sr stable
  have eq : #(block (pool U p) none) = #(block (pool U q) none) :=
    Nat.add_right_cancel ((count_blank hp sr).trans (count_blank hq ss).symm)
  obtain ⟨t, ht, bl, even, cap⟩ := replace_blanks lam (pool_full hp sr) start eq
  have hx := unpool_balanced hq ss bl ht
  refine ⟨_, hx, ?_, total_edits sr hp s hu bl cap⟩
  rw [← sub_nonpos, pool_cost rep hx hq ss (fun _ hi => unpool_fixed bl hi),
    pool_unpool bl, sub_nonpos]
  exact good_pool pos bl even

end BalancedExchange
