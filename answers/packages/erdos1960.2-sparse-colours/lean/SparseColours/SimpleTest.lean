module

public import SparseColours.LeafStep

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

variable {m : ℕ} {q : ℕ} [NeZero q]

lemma last_list {E : Type} (x : Multiset E) (ω : Fin m → E) :
    lastGraph x ω = ↑(List.ofFn ω) + x := by
  induction m generalizing x with
  | zero => simp [lastGraph,history]
  | succ m ih =>
    rw [last_succ,ih,List.ofFn_succ]
    change (↑(List.ofFn (Fin.tail ω)) : Multiset E) + ω 0 ::ₘ x =
      ((ω 0 ::ₘ ↑(List.ofFn (Fin.tail ω))) + x)
    rw [Multiset.add_cons,Multiset.cons_add]

lemma last_distinct (ω : Fin m → Pair V) :
    ((lastGraph 0 ω).map key).Nodup ↔ Function.Injective (fun i => key (ω i)) := by
  rw [last_list,add_zero]
  change ((↑((List.ofFn ω).map key)) : Multiset (Finset V)).Nodup ↔ _
  rw [Multiset.coe_nodup,List.map_ofFn,List.nodup_ofFn]
  rfl

lemma unused_key {x : Graph V} {e : Pair V} (hd : degree (incident e.val.1) x = 0) :
    key e ∉ x.map key := by
  intro h
  obtain ⟨a,ha,he⟩ := Multiset.mem_map.mp h
  apply degree_miss hd a ha
  rcases same_key.mp he with rfl|rfl
  · simp [incident]
  · simp [incident,flipPair]

lemma leaf_opt (hq : 3 ≤ q) (x : Graph V) (e : Pair V) (hd : degree (incident e.val.1) x = 0) :
    opt q (e ::ₘ x) = opt q x := by
  refine le_antisymm (le_of_not_gt ?_) (opt_mono q (Multiset.le_cons_self _ _))
  intro hh
  apply identify_fails q hq x e.val.1
    (mem_filter.mpr ⟨mem_univ _,e,by simp [incident],hh⟩)
  obtain ⟨c,hc⟩ := exists_opt q x
  exact ⟨c,0,(cost_mono q (rest_le _ _) c).trans hc.le,
    fun a ha hi => (degree_miss hd a ha hi).elim⟩

def success (q : ℕ) [NeZero q] (r : ℕ) (x : Graph V) : ℝ :=
  if (x.map key).Nodup then feasible q r x else 0

lemma success_nn (r : ℕ) (x : Graph V) : 0 ≤ success q r x := by
  unfold success feasible
  split_ifs <;> norm_num

lemma success_le (r : ℕ) (x : Graph V) : success q r x ≤ 1 := by
  unfold success feasible
  split_ifs <;> norm_num

lemma leaf_success (hq : 3 ≤ q) (r : ℕ) (x : Graph V) (e : Pair V)
    (hd : degree (incident e.val.1) x = 0) : success q r (e ::ₘ x) = success q r x := by
  simp only [success,Multiset.map_cons,Multiset.nodup_cons,unused_key hd,not_false_eq_true,
    true_and,feasible,leaf_opt hq x e hd]

def proportion (V : Type) [Fintype V] (m : ℕ) := allowed V m / words V m

def survivesAt (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r m : ℕ) :=
  avg (fun ω : Fresh V m => feasible q r (lastGraph 0 ω.val))

lemma survivesAt_nn (r m : ℕ) : 0 ≤ survivesAt V q r m :=
  avg_nonneg fun _ => feasible_nonneg _ _ _

lemma success_prob (hm : m ≤ lengthAll V) (r : ℕ) :
    draws (success q r) m (0 : Graph V) = proportion V m * survivesAt V q r m := by
  have hh (ω : Fin m → Pair V) : success q r (lastGraph 0 ω) =
      if Function.Injective (fun i => key (ω i)) then feasible q r (lastGraph 0 ω) else 0 := by
    simp only [success,last_distinct]
  have hs : (∑ ω : Fin m → Pair V, success q r (lastGraph 0 ω)) =
      ∑ ω : Fresh V m, feasible q r (lastGraph 0 ω.val) := by
    simp only [hh]
    rw [← sum_filter]
    exact sum_subtype _ (by intro x; exact mem_filter.trans (and_iff_right (mem_univ _))) _
  rw [← last_avg,avg,hs,proportion,survivesAt,avg]
  have ha : 0 < (Fintype.card (Fresh V m):ℝ) := allowed_pos hm
  unfold allowed words
  field_simp


lemma proportion_step (hn : 2 ≤ Fintype.card V) (hm : m ≤ lengthAll V) :
    proportion V (m+1) ≤ proportion V m := by
  rw [proportion,proportion,div_le_div_iff₀ (words_pos hn (m+1)) (words_pos hn m),
    allowed_succ hm,words_succ]
  linarith only [mul_nonneg (mul_nonneg (allowed_pos hm).le (words_pos hn m).le)
    (Nat.cast_nonneg m)]

lemma survive_difference {Γ : ℕ} (hn : 4 ≤ Fintype.card V) (hq : 3 ≤ q) (r : ℕ)
    (h : m ≤ Γ * Fintype.card V) (hm : m < lengthAll V) :
    survivesAt V q r m - survivesAt V q r (m+1) ≤
      (penalty Γ * Real.exp (4*Γ) * 6) / Real.sqrt (Fintype.card V) := by
  have hn' : 2 ≤ Fintype.card V := by omega
  have he := transport_step hn' m (success_nn (V:=V) (q:=q) r)
    (success_le _) (leaf_success hq r)
  rw [success_prob hm.le,success_prob (Nat.succ_le_of_lt hm)] at he
  have hp : 0 < penalty Γ := Real.exp_pos _
  have hk : 1 ≤ penalty Γ * proportion V m := by
    rw [proportion,← mul_div_assoc,le_div_iff₀ (words_pos hn' _),one_mul]
    exact birthday hn' h hm.le
  have hr := one_le_mul_of_one_le_of_one_le hk (decay_bound hn h)
  have hh : decay V ^ m * (proportion V m *
      (survivesAt V q r m - survivesAt V q r (m+1))) ≤ 6 / Real.sqrt (Fintype.card V) := by
    refine le_trans ?_ he
    rw [mul_sub (proportion V m)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (proportion_step hn' hm.le) (survivesAt_nn _ _)) _)
        (pow_nonneg (decay_nn hn') _)
  by_cases hpos : 0 ≤ survivesAt V q r m - survivesAt V q r (m+1)
  · refine (le_mul_of_one_le_left hpos hr).trans ?_
    have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg hp.le (Real.exp_pos (4*Γ)).le)
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  · exact (le_of_not_ge hpos).trans (by positivity)

end SparseColours.Occ
