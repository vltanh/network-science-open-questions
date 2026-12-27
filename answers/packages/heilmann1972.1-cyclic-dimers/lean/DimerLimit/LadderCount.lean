module

public import DimerLimit.LadderSplit

@[expose] public section

open Finset

namespace DimerLimit.Ladder

variable {h i : ℕ} {s : Bool} {M N : Edges ℕ} {e : Finset ℕ} {a : ℝ}

noncomputable def peak (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | h+1 => a ^ (h+1) * peak a h

theorem peak_pos (pa : 0 < a) (h : ℕ) : 0 < peak a h := by
  induction h with
  | zero => simp [peak]
  | succ h ih => rw [peak]; exact mul_pos (pow_pos pa _) ih

theorem act_pos (pa : 0 < a) (h : ℕ) (e : Finset ℕ) : 0 < activity a h e := by
  induction h with
  | zero => simp [activity]
  | succ h ih => rw [activity]; split
                 · exact mul_pos pa ih
                 · exact ih

theorem act_out (a : ℝ) (out : ¬ e ⊆ block h) : activity a h e = 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [activity,ite_eq_right out]
    exact ih (fun sub => out (sub.trans (sub_block (Nat.le_succ h))))

theorem next_mass (a : ℝ) (hn : N ∈ ensemble (graph (h+1))) :
    mass (activity a (h+1)) N = a ^ #N * mass (activity a h) (prev h N) := by
  have eq : ∏ e ∈ N, activity a (h+1) e = ∏ e ∈ N, a * activity a h e := by
    refine prod_congr rfl ?_
    intro e he
    rw [activity,ite_eq_left (graph_sub ((mem_ensemble.mp hn).1 he))]
  have rest : ∏ e ∈ prev h N, activity a h e = ∏ e ∈ N, activity a h e := by
    apply prod_subset (prev_sub _ _)
    intro e he ne
    exact act_out a (fun sub => ne (mem_inside.mpr ⟨he,sub⟩))
  rw [mass,eq,prod_mul_distrib,prod_const,mass,rest]

theorem wt_nonneg (pa : 0 < a) (hm : M ∈ ensemble (graph h)) :
    0 ≤ mass (activity a h) M :=
  mass_nonneg (fun e _ => (act_pos pa h e).le) (mem_ensemble.mp hm).1

theorem peak_bound (ha : 1 ≤ a) (hm : M ∈ ensemble (graph h)) :
    mass (activity a h) M ≤ peak a h := by
  have pa := lt_of_lt_of_le zero_lt_one ha
  induction h generalizing M with
  | zero =>
    have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero (card_le hm))
    simp [emp,mass,peak]
  | succ h ih =>
    rw [next_mass _ hm,peak]
    exact mul_le_mul (pow_le_pow_right₀ ha (card_le hm)) (ih (old hm))
      (wt_nonneg pa (old hm)) (pow_nonneg pa.le _)

theorem weak_bound (ha : 1 ≤ a) (h : ℕ) (T : Finset (Edges ℕ))
    (sub : T ⊆ ensemble (graph (h+1))) (weak : ∀ N ∈ T, #N ≠ h+1) :
    ∑ N ∈ T, mass (activity a (h+1)) N ≤ 8 * a ^ h * part (graph h) (activity a h) := by
  have pa := lt_of_lt_of_le zero_lt_one ha
  let Y := ensemble (graph h) ×ˢ (stage h).powerset
  let f (p : Edges ℕ × Edges ℕ) := a ^ h * mass (activity a h) p.1
  have eq : ∑ p ∈ Y, f p = 8 * a ^ h * part (graph h) (activity a h) := by
    have c : #(stage h) = 3 := by
      have n : rung h ∉ ({rail h false,rail h true} : Edges ℕ) := by simp [rung_rail_ne]
      rw [stage,card_insert_of_notMem n,card_pair (show rail h false ≠ rail h true from rail_ne h false)]
    simp only [Y,sum_product,f,sum_const,card_powerset,c,nsmul_eq_mul,← mul_sum,part]
    norm_num
    ring
  rw [← eq]
  apply push_sum (fun N => (prev h N, N \ prev h N))
  · exact fun N hn => mem_product.mpr ⟨old (sub hn),mem_powerset.mpr (extensions (sub hn))⟩
  · intro M hm N hn eq
    have u := congrArg (fun p : Edges ℕ × Edges ℕ => p.1 ∪ p.2) eq
    simpa [union_sdiff_of_subset (prev_sub h M),union_sdiff_of_subset (prev_sub h N)] using u
  · intro N hn
    have le := card_le (sub hn)
    have ne := weak N hn
    rw [next_mass _ (sub hn)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by omega : #N ≤ h))
      (wt_nonneg pa (old (sub hn)))
  · exact fun p hp => mul_nonneg (pow_nonneg pa.le _) (wt_nonneg pa (mem_product.mp hp).1)

theorem sealed_bound (ha : 1 ≤ a) (h : ℕ) (T : Finset (Edges ℕ))
    (sub : T ⊆ ensemble (graph (h+1))) (full : ∀ N ∈ T, #N = h+1)
    (closed : ∀ N ∈ T, Both (h+1) N) :
    ∑ N ∈ T, mass (activity a (h+1)) N ≤ a ^ (h+1) * part (graph h) (activity a h) := by
  have pa := lt_of_lt_of_le zero_lt_one ha
  rw [part,mul_sum]
  apply push_sum (prev h)
  · exact fun N hn => old (sub hn)
  · intro M hm N hn eq
    have cm := sealed (sub hm) (full _ hm) (closed _ hm)
    have cn := sealed (sub hn) (full _ hn) (closed _ hn)
    rw [eq] at cm
    exact cm.trans cn.symm
  · intro N hn
    rw [next_mass _ (sub hn),full _ hn]
  · exact fun M hm => mul_nonneg (pow_nonneg pa.le _) (wt_nonneg pa hm)

theorem active_bound (ha : 1 ≤ a) (h : ℕ) (T : Finset (Edges ℕ))
    (sub : T ⊆ ensemble (graph h)) (full : ∀ N ∈ T, #N = h)
    (open_tip : ∀ N ∈ T, ¬ Both h N) :
    ∑ N ∈ T, mass (activity a h) N ≤ 2 * peak a h := by
  classical
  have p (N : Edges ℕ) (hn : N ∈ T) : ∃ s, free N (tip h s) := by
    by_contra no
    exact open_tip N hn fun s f => no ⟨s,f⟩
  let f (N : Edges ℕ) := if hn : N ∈ T then (p N hn).choose else false
  have hf (N) (hn : N ∈ T) : free N (tip h (f N)) := by
    simp only [f,dite_eq_left hn]
    exact (p N hn).choose_spec
  have inj : Set.InjOn f T := by
    intro M hm N hn eq
    have u := hf M hm
    rw [eq] at u
    exact active_unique (sub hm) (sub hn) (full _ hm) (full _ hn) u (hf N hn)
  have le := push_sum (s := T) (t := ({false,true} : Finset Bool)) (g := fun _ => peak a h)
    f (fun N _ => by cases f N <;> simp) inj (fun N hn => peak_bound ha (sub hn))
    (fun _ _ => (peak_pos (zero_lt_one.trans_le ha) h).le)
  simpa [two_mul] using le

theorem recurrence (ha : 1 ≤ a) (h : ℕ) :
    part (graph (h+1)) (activity a (h+1)) ≤
    (a ^ (h+1) + 8 * a ^ h) * part (graph h) (activity a h) + 2 * peak a (h+1) := by
  classical
  let E := ensemble (graph (h+1))
  let T := E.filter fun M => #M = h+1
  let w := mass (activity a (h+1))
  let C := Both (h+1)
  have wo := weak_bound ha h (E.filter fun M => ¬ #M = h+1) (filter_subset _ _)
    (fun _ hm => (mem_filter.mp hm).2)
  have cl := sealed_bound ha h (T.filter C)
    ((filter_subset _ _).trans (filter_subset _ _))
    (fun _ hm => (mem_filter.mp (mem_filter.mp hm).1).2) (fun _ hm => (mem_filter.mp hm).2)
  have op := active_bound ha (h+1) (T.filter fun M => ¬ C M)
    ((filter_subset _ _).trans (filter_subset _ _))
    (fun _ hm => (mem_filter.mp (mem_filter.mp hm).1).2) (fun _ hm => (mem_filter.mp hm).2)
  change ∑ M ∈ E, w M ≤ _
  have s : ∑ M ∈ E, w M = (∑ M ∈ T with C M, w M) + (∑ M ∈ T with ¬ C M, w M) +
      ∑ M ∈ E with ¬ #M = h+1, w M := by
    rw [sum_filter_add_sum_filter_not]
    exact (sum_filter_add_sum_filter_not E (fun M => #M = h+1) w).symm
  rw [s]
  apply le_trans (add_le_add (add_le_add cl op) wo)
  exact le_of_eq (by ring)

theorem count_bound (ha : 1 ≤ a) (big : 16 * (h : ℝ) ≤ a) :
    part (graph h) (activity a h) ≤ 2 * (2 * h + 1 : ℝ) * peak a h := by
  have pa := zero_lt_one.trans_le ha
  induction h with
  | zero =>
    have emp : Matching (∅ : Edges ℕ) := by simp [Matching]
    have eq : ensemble (graph 0) = {∅} := by
      ext M
      simp
      rintro rfl
      exact emp
    rw [part,eq,sum_singleton]
    norm_num [mass,peak]
  | succ h ih =>
    push_cast at big ⊢
    have aux := ih (by linarith)
    apply le_trans (recurrence ha h)
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left aux
      (by positivity : 0 ≤ a ^ (h+1) + 8 * a ^ h)) (2 * peak a (h+1)))
    rw [peak,pow_succ]
    have bound := mul_le_mul_of_nonneg_right (show 8 * (2 * (h : ℝ) + 1) ≤ a by linarith)
      (mul_nonneg (pow_nonneg pa.le h) (peak_pos pa h).le)
    linarith only [bound]

end DimerLimit.Ladder
