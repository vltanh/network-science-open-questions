module

public import ScoreLift.RecoveryBatch

@[expose] public section

namespace ScoreLift.Recovery

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : List ℕ}

def upper (s : Fin n → ℕ) (F : Fiber s) (e : Σ i : Fin n, Fin i.val) : Bool :=
  F.val ⟨e.2.val,lt_trans e.2.isLt e.1.isLt⟩ e.1

lemma upper_injective (s : Fin n → ℕ) : Function.Injective (upper s) := by
  intro F G he
  have equal (i j : Fin n) (hij : i < j) : F.val i j = G.val i j :=
    congrFun he ⟨j,⟨i.val,hij⟩⟩
  apply Subtype.ext
  funext i j
  rcases lt_trichotomy i j with h|rfl|h
  · exact equal i j h
  · exact (F.property.1.1 i).trans (G.property.1.1 i).symm
  rw [F.property.1.2 _ _ h.ne,G.property.1.2 _ _ h.ne,equal j i h]

lemma index_sum (n : ℕ) : (∑ i : Fin n, i.val) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,Nat.choose_succ_succ n 1,Nat.choose_one_right]
    simpa only [Fin.val_castSucc,Fin.val_last,ih] using Nat.add_comm (n.choose 2) n

lemma answer_bound (s : List ℕ) : (queryCount s).size ≤ s.length.choose 2 + 1 := by
  have h := Nat.card_le_card_of_injective _ (upper_injective s.get)
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [Nat.card_fun,hb,Nat.card_sigma] at h
  simp only [Nat.card_fin,index_sum] at h
  exact (Nat.size_le_size h).trans (le_of_eq Nat.size_pow)

lemma wins_bound (hf : Nonempty (Fiber s.get)) (i : Fin s.length) : s.get i < s.length := by
  obtain ⟨F⟩ := hf
  rw [← congrFun F.property.2 i]
  calc
    wins F.val i < ∑ _j : Fin s.length, 1 := by
      apply sum_lt_sum
      · intro j _
        cases F.val i j <;> decide
      exact ⟨i,mem_univ _,by simp [F.property.1.1]⟩
    _ = s.length := by simp

lemma unary_bound (hf : Nonempty (Fiber s.get)) : unaryLength s ≤ s.length^2 := by
  rw [unaryLength,list_sum]
  have h : (∑ i, (s.get i + 1)) ≤ ∑ _i : Fin s.length, s.length :=
    sum_le_sum (fun i _ => wins_bound hf i)
  simpa [sum_add_distrib,pow_two,add_comm] using h

lemma map_bound {α : Type} {B : List α} {f : α → ℕ} {N : ℕ} (h : ∀ a ∈ B, f a ≤ N) :
    (B.map f).sum ≤ B.length*N := by
  have hs := List.sum_le_length_nsmul (B.map f) N (fun x hx => by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact h a ha)
  simpa using hs

variable {r c P : List ℕ} {U M p : ℕ}

lemma limit_bound (r c : List ℕ) :
    primeLimit r.length c.length ≤ 32*(unaryLength r + unaryLength c + 2)^4 := by
  let t := unaryLength r + unaryLength c
  have hm : r.length + c.length ≤ t := by simp only [t,unaryLength];omega
  have hmn := Nat.mul_le_mul (show r.length ≤ t by omega) (show c.length ≤ t by omega)
  have h : r.length+c.length+2+r.length*c.length+2 ≤ (t+2)^2 := by nlinarith
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h 2).trans (by rw [← pow_mul]))

lemma length_bound (hn : P.Nodup) (hs : ∀ p ∈ P, 0 < p ∧ p ≤ U) : P.length ≤ U := by
  have h : P.toFinset ⊆ Ioc 0 U := by
    intro p hp
    exact mem_Ioc.mpr (hs p (List.mem_toFinset.mp hp))
  have ht := card_le_card h
  simpa only [List.toFinset_card_of_nodup hn,Nat.card_Ioc,Nat.sub_zero] using ht

lemma product_bound (hn : P.Nodup) (hs : ∀ p ∈ P, 0 < p ∧ p ≤ U) : P.prod ≤ 2^(U^2) := by
  calc
    _ = ∏ p ∈ P.toFinset, p := list_prod hn
    _ ≤ ∏ _p ∈ P.toFinset, 2^U := prod_le_prod (fun p hp =>
      (hs p (List.mem_toFinset.mp hp)).2.trans Nat.lt_two_pow_self.le)
    _ = (2^U)^P.length := by rw [prod_const,List.toFinset_card_of_nodup hn]
    _ ≤ (2^U)^U := Nat.pow_le_pow_right (by positivity) (length_bound hn hs)
    _ = _ := by rw [← pow_mul,pow_two U]

lemma base_size (k M : ℕ) (h : 0 < p ∧ p ≤ U) : ((inverseBase k M p)^(p-2)).size ≤ U^2+1 := by
  have hbase : inverseBase k M p ≤ 2^U :=
    (Nat.mod_lt _ h.1).le.trans (h.2.trans Nat.lt_two_pow_self.le)
  have hpow : (inverseBase k M p)^(p-2) ≤ 2^(U^2) := by
    rw [pow_two U,pow_mul]
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right (by positivity) ((Nat.sub_le _ _).trans h.2))
  exact (Nat.size_le_size hpow).trans (le_of_eq Nat.size_pow)

lemma terms_bound (k M : ℕ) (answers : List ℕ) (hs : ∀ p ∈ P, 0 < p ∧ p ≤ U) :
    (List.zipWith (contribution k M) P answers).sum ≤ P.length * (M*U*U) := by
  induction P generalizing answers with
  | nil => simp
  | cons p P ih =>
    cases answers with
    | nil => simp
    | cons a tail =>
      obtain ⟨hp,hu⟩ := hs p (List.mem_cons_self)
      have hv : contribution k M p a ≤ M*U*U := by
        rw [contribution,Nat.powMod_def]
        exact Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.div_le_self _ _) ((Nat.mod_lt _ hp).le.trans hu))
          ((Nat.mod_lt _ hp).le.trans hu)
      rw [List.length_cons,Nat.succ_mul,add_comm,List.zipWith_cons_cons,List.sum_cons]
      exact Nat.add_le_add hv (ih tail (fun q hq => hs q (List.mem_cons_of_mem _ hq)))

lemma sum_size (k : ℕ) (answers : List ℕ) (hn : P.Nodup) (hs : ∀ p ∈ P, 0 < p ∧ p ≤ U) :
    (crtTerms k P answers).sum.size ≤ 4*U^2+1 := by
  let e := 2^(U^2)
  have hu : U ≤ e := (Nat.le_self_pow (by decide : 2 ≠ 0) U).trans Nat.lt_two_pow_self.le
  have hb : (crtTerms k P answers).sum ≤ 2^(4*U^2) := by
    calc
      _ ≤ P.length * (P.prod*U*U) := terms_bound _ _ _ hs
      _ ≤ e * (e*e*e) := Nat.mul_le_mul ((length_bound hn hs).trans hu)
        (Nat.mul_le_mul (Nat.mul_le_mul (product_bound hn hs) hu) hu)
      _ = _ := by rw [Nat.mul_comm 4,pow_mul];change _ = e^4;ring
  exact (Nat.size_le_size hb).trans (le_of_eq Nat.size_pow)

lemma query_length {k t : ℕ} (hk : 3 ≤ k) (ht : r.length ≤ t)
    (hs : ∀ p ∈ chosen r c, 0 < p ∧ p ≤ U) (h : s ∈ batch k r c) :
    s.length ≤ t + U^(k+1) ∧ Nonempty (Fiber s.get) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  obtain ⟨he,hq,_⟩ := one_query hk hp
  exact ⟨he.trans_le (Nat.add_le_add ht (Nat.pow_le_pow_left (hs p hp).2 _)),hq.1⟩

end

end ScoreLift.Recovery
