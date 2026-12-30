module

public import MayerRatios.Leaves

@[expose] public section

namespace MayerRatios.Tree

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ}

def twice (t : Tree ι) (p q : Option ι) := (t.attach p).attach (q.map some)

omit [Fintype ι] in
lemma twice_inj {t u : Tree ι} {p q p' q' : Option ι} (h : t.twice p q = u.twice p' q') :
    t = u ∧ p = p' ∧ q = q' := by
  obtain ⟨a,b⟩ := attach_inj h
  obtain ⟨c,g⟩ := attach_inj a
  exact ⟨c,g,Option.map_injective (Option.some_injective _) b⟩

lemma two_leaves (t : Tree ι) (p q : Option ι) :
    none ∈ (t.twice p q).leaves ∧ some none ∈ (t.twice p q).leaves := by
  refine ⟨new_leaf .., (old_leaf _ _ _).mpr ⟨?_,new_leaf ..⟩⟩
  cases q <;> simp

lemma twice_change (t : Tree ι) (p q : Option ι) :
    #(t.twice p q).leaves ≤ #t.leaves + 2 :=
  le_trans ((t.attach p).leaf_change _).2 (Nat.succ_le_succ (t.leaf_change p).2)

private lemma mark_swap [DecidableEq ι] (hf : Repulsive f) (g : ℕ → ℝ) (i j : ι) :
    (∑ t : Tree ι, if i ∈ t.leaves then t.integralWeight f * g #t.leaves else 0) =
    (∑ t : Tree ι, if j ∈ t.leaves then t.integralWeight f * g #t.leaves else 0) := by
  let e := Equiv.swap i j
  refine Fintype.sum_equiv (relabel e) _ _ fun t => ?_
  have a : j ∈ (relabel e t).leaves ↔ i ∈ t.leaves :=
    (show e i = j by simp [e]) ▸ leaves_relabel e t i
  simp only [a, integral_relabel hf, card_relabel]

lemma single_count (hf : Repulsive f) (ι : Type) [Fintype ι] (g : ℕ → ℝ) :
    (∑ t : Tree (Option ι), t.integralWeight f * g #t.leaves * #t.leaves) =
      (Fintype.card (Option ι) : ℝ) *
        ∑ t : Tree ι, ∑ p, (t.attach p).integralWeight f * g #(t.attach p).leaves := by
  let M := fun t : Tree (Option ι) => t.integralWeight f * g #t.leaves
  have single (i : Option ι) :
      (∑ t : Tree (Option ι), if i ∈ t.leaves then M t else 0) =
        ∑ t : Tree ι, ∑ p, M (t.attach p) := by
    rw [show (∑ t : Tree (Option ι), if i ∈ t.leaves then M t else 0) =
      ∑ t : Tree (Option ι), if none ∈ t.leaves then M t else 0 from mark_swap hf g i none,
      ← sum_filter, ← Fintype.sum_prod_type']
    symm
    refine sum_bij (fun tp _ => tp.1.attach tp.2)
      (fun tp _ => mem_filter.mpr ⟨mem_univ _,new_leaf ..⟩) ?_ ?_ (by intros; rfl)
    · rintro ⟨t,p⟩ _ ⟨u,q⟩ _ h
      exact Prod.ext (attach_inj h).1 (attach_inj h).2
    · intro u hu
      obtain ⟨t,p,a⟩ := exists_attach u (mem_filter.mp hu).2
      exact ⟨(t,p),mem_univ _,a⟩
  have a := sum_congr (s₁ := univ) rfl fun i _ => single i
  rw [sum_comm] at a
  simpa [← sum_filter, M,mul_comm,mul_left_comm,mul_assoc] using a


private lemma move_pair {α : Type} [DecidableEq α] (a b i j : α)
    (hab : a ≠ b) (hij : i ≠ j) : ∃ e : Equiv.Perm α, e a = i ∧ e b = j := by
  let e := Equiv.swap a i
  have t : e a = i := Equiv.swap_apply_left ..
  have h : e b ≠ i := t ▸ e.injective.ne hab.symm
  exact ⟨e.trans (Equiv.swap (e b) j),by simp [t,Equiv.swap_apply_of_ne_of_ne h.symm hij],
    by simp⟩

/-- Ordered pairs of new leaves come from distinct labels in the larger tree. -/
lemma double_count (hf : Repulsive f) (c : ℝ) :
    let J := Option (Option ι)
    (Fintype.card J : ℝ) * ((Fintype.card J : ℝ)-1) *
      (∑ t : Tree ι, ∑ p, ∑ q, (t.twice p q).integralWeight f /
        (max c (#(t.twice p q).leaves:ℝ))^2) ≤
      ∑ r : Tree J, r.integralWeight f := by
  intro J
  let m := fun r : Tree J => r.integralWeight f / (max c (#r.leaves:ℝ))^2
  let Y := ∑ t : Tree ι, ∑ p, ∑ q, m (t.twice p q)
  let F := fun (i j : J) (r : Tree J) =>
    if i ∈ r.leaves ∧ j ∈ r.leaves then m r else 0
  have at_pair (i j : J) (hij : i ≠ j) : Y ≤ ∑ r, F i j r := by
    obtain ⟨e,a,b⟩ := move_pair (none : J) (some none) i j (by simp) hij
    let em : Tree ι × Option ι × Option ι ↪ Tree J :=
      ⟨fun v => relabel e (v.1.twice v.2.1 v.2.2),by
        rintro ⟨t,p,q⟩ ⟨u,p',q'⟩ eq
        obtain ⟨d₁,d₂,d₃⟩ := twice_inj ((relabel e).injective eq)
        exact Prod.ext d₁ (Prod.ext d₂ d₃)⟩
    have pos (r : Tree J) : 0 ≤ F i j r := by
      unfold F m
      split
      · exact div_nonneg (integral_range _ hf).1 (sq_nonneg _)
      · exact le_rfl
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := univ.map em)
      (subset_univ _) (fun r _ _ => pos r))
    rw [sum_map,Fintype.sum_prod_type]
    unfold Y
    refine sum_le_sum fun t _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    have h := two_leaves t p q
    have hi : i ∈ (relabel e (t.twice p q)).leaves := a ▸ (leaves_relabel _ _ _).mpr h.1
    have hj : j ∈ (relabel e (t.twice p q)).leaves := b ▸ (leaves_relabel _ _ _).mpr h.2
    change m (t.twice p q) ≤ F i j (relabel e (t.twice p q))
    simp [F,m,hi,hj,integral_relabel hf]
  have sum_pair (r : Tree J) : ∑ i, ∑ j ∈ univ.erase i, F i j r ≤ r.integralWeight f := by
    let g := fun i j => F i j r
    have b : 0 ≤ m r := div_nonneg (r.integral_range hf).1 (sq_nonneg _)
    have u (i j : J) : 0 ≤ g i j := by unfold g F; split <;> first | exact b | exact le_rfl
    apply le_trans (b := ∑ i, ∑ j, g i j) (sum_le_sum fun i _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => u i j)
    have a : (∑ i, ∑ j, g i j) = (#r.leaves:ℝ)^2 * m r := by
      simp [g,F,ite_and,sq,mul_assoc]
    rw [a]
    have h0 := (r.integral_range hf).1
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right c _) 2) b)
    unfold m
    by_cases z : (max c (#r.leaves:ℝ)) ^ 2 = 0
    · simp [z,h0]
    rw [mul_div_cancel₀ _ z]
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ.erase i)
    fun j hj => at_pair i j (mem_erase.mp hj).1.symm
  simp only [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos (α := J)),Nat.cast_one] at h
  rw [← mul_assoc] at h
  apply h.trans
  simp_rw [sum_comm (s := univ.erase _) (t := univ)]
  rw [sum_comm]
  exact sum_le_sum fun r _ => sum_pair r

end
end MayerRatios.Tree
