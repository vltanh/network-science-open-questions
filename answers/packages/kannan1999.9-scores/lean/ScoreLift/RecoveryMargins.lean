module

public import ScoreLift.Primes

@[expose] public section

namespace ScoreLift.Recovery

open Finset
open scoped BigOperators Classical

noncomputable section

variable {m n : ℕ} {r c : List ℕ}

lemma list_sum (xs : List ℕ) : xs.sum = ∑ i, xs.get i :=
  (congrArg List.sum (List.ofFn_get xs)).symm.trans List.sum_ofFn

lemma allowed : balanced r c = true ↔
    (∀ i, r.get i ≤ c.length) ∧ (∀ i, c.get i ≤ r.length) ∧
      (∑ i, r.get i) = ∑ i, c.get i := by
  simp only [balanced,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,
    list_sum r,list_sum c]
  constructor
  · rintro ⟨⟨hr,hc⟩,ht⟩
    exact ⟨fun i => hr _ (r.get_mem i),fun i => hc _ (c.get_mem i),ht⟩
  rintro ⟨hr,hc,ht⟩
  exact ⟨⟨fun _ h => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h;exact hr i,
    fun _ h => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h;exact hc i⟩,ht⟩

lemma bool_bound (f : Fin n → Bool) : ∑ i, (f i).toNat ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, 1 := sum_le_sum (fun i _ => by cases f i <;> decide)
    _ = _ := by simp

lemma table_balanced (X : Tables r.get c.get) : balanced r c = true := by
  apply allowed.mpr
  refine ⟨fun i => ?_,fun j => ?_,?_⟩
  · rw [← congrFun X.property.1 i]
    exact bool_bound _
  · rw [← congrFun X.property.2 j]
    exact bool_bound _
  have h₁ := sum_congr rfl (s₁ := univ) (fun i _ => congrFun X.property.1 i)
  have h₂ := sum_congr rfl (s₁ := univ) (fun i _ => congrFun X.property.2 i)
  rw [← h₁,← h₂]
  unfold rows cols
  exact sum_comm

lemma invalid_zero (h : balanced r c ≠ true) : Nat.card (Tables r.get c.get) = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun X => h (table_balanced X)⟩)

lemma zero_input {f : Fin m → ℕ} {g : Fin n → ℕ} (hm : m = 0 ∨ n = 0)
    (hf : ∀ i, f i ≤ n) (hg : ∀ j, g j ≤ m) : Nat.card (Tables f g) = 1 := by
  have hf' (i : Fin m) : f i = 0 := by have := hf i;have := i.isLt;omega
  have hg' (j : Fin n) : g j = 0 := by have := hg j;have := j.isLt;omega
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · refine ⟨fun X Y => Subtype.ext ?_⟩
    funext i j
    have := i.isLt
    have := j.isLt
    omega
  refine ⟨⟨fun _ _ => false,?_,?_⟩⟩
  · exact funext fun i => by simp [rows,hf']
  exact funext fun j => by simp [cols,hg']

lemma table_bound (f : Fin m → ℕ) (g : Fin n → ℕ) : Nat.card (Tables f g) ≤ 2^(m*n) := by
  have h := Nat.card_le_card_of_injective (fun x : Tables f g => x.val) Subtype.val_injective
  have b : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  unfold Sheet at h
  rw [Nat.card_fun,Nat.card_fun,b,Nat.card_fin,Nat.card_fin,← pow_mul,mul_comm n m] at h
  exact h

end

end ScoreLift.Recovery
