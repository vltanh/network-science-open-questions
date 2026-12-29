module

public import FiberBound.Winners
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Layer

open Incidence
open scoped BigOperators

variable {Q : Type}

def oneIf (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma yes {p : Prop} (h : p) : oneIf p = 1 := ite_eq_left h
@[simp] lemma no {p : Prop} (h : ¬p) : oneIf p = 0 := ite_eq_right h

lemma oneIf_nonneg (p : Prop) : 0 ≤ oneIf p := by unfold oneIf; split <;> norm_num

lemma oneIf_le (p : Prop) : oneIf p ≤ 1 := by unfold oneIf; split <;> norm_num

lemma sum_oneIf (A : Finset Q) (p : Q → Prop) [DecidablePred p] :
    ∑ a ∈ A, oneIf (p a) = ((A.filter p).card:ℝ) := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by unfold oneIf; split_ifs <;> rfl

@[simp] lemma chosen_one (J : Finset Q) : chosen J 1 = J := by
  ext i
  exact mem_chosen _ _ _

@[simp] lemma mem_chosen_apply (J : Finset Q) (a : Equiv.Perm Q) (i : Q) :
    a i ∈ chosen J a ↔ i ∈ J := by simp [mem_chosen]

lemma chosen_sub (A B : Finset Q) (a : Equiv.Perm Q) :
    chosen A a ⊆ chosen B a ↔ A ⊆ B := by
  constructor
  · intro h i hi
    exact (mem_chosen_apply _ _ _).mp (h ((mem_chosen_apply _ _ _).mpr hi))
  · exact map_subset_map.mpr

lemma relabel_sub {A B : Finset Q} (h : A.card ≤ B.card) :
    ∃ a : Equiv.Perm Q, chosen A a ⊆ B := by
  obtain ⟨C,hc,h⟩ := exists_subset_card_eq h
  obtain ⟨a,ha⟩ := Equiv.Perm.exists_map_finset_eq A C h.symm
  exact ⟨a,by unfold chosen; rw [ha]; exact hc⟩

variable [Fintype Q]

def eligible (J L : Finset Q) := univ.filter fun σ => L ⊆ chosen J σ

@[simp] lemma mem_eligible (J L : Finset Q) (σ : Equiv.Perm Q) :
    σ ∈ eligible J L ↔ L ⊆ chosen J σ := by simp [eligible]

lemma eligible_nonempty {J L : Finset Q} (h : L.card ≤ J.card) : (eligible J L).Nonempty := by
  obtain ⟨a,ha⟩ := relabel_sub h
  refine ⟨a⁻¹,(mem_eligible _ _ _).mpr ?_⟩
  rw [← chosen_sub L _ a,← choose_product,mul_inv_cancel,chosen_one]
  exact ha

lemma eligible_move (J L : Finset Q) (a σ : Equiv.Perm Q) :
    a * σ ∈ eligible J (chosen L a) ↔ σ ∈ eligible J L := by
  rw [mem_eligible,mem_eligible,choose_product J a,chosen_sub]

@[simp] lemma card_move (J L : Finset Q) (a : Equiv.Perm Q) :
    (eligible J (chosen L a)).card = (eligible J L).card := by
  exact (card_equiv (Equiv.mulLeft a) (fun σ => (eligible_move _ _ _ σ).symm)).symm

def pattern (A B : Finset Q) (i : Q) := (decide (i ∈ A),decide (i ∈ B))

lemma card_pattern (A B : Finset Q) (z : Bool × Bool) :
    Fintype.card {i // pattern A B i = z} =
    match z with
    | (true,true) => (A ∩ B).card
    | (true,false) => A.card-(A ∩ B).card
    | (false,true) => B.card-(A ∩ B).card
    | (false,false) => Fintype.card Q-(A.card+B.card-(A ∩ B).card) := by
  rw [Fintype.card_subtype]
  rcases z with ⟨_|_,_|_⟩
  · have h : (univ.filter fun i => pattern A B i = (false,false)) = (A ∪ B)ᶜ := by
      ext; simp [pattern]
    rw [h,card_compl]
    have hu := card_union_add_card_inter A B
    dsimp
    omega
  · have h : (univ.filter fun i => pattern A B i = (false,true)) = B \ A := by
      ext; simp [pattern,and_comm]
    rw [h]
    have hu := card_sdiff_add_card_inter B A
    rw [inter_comm] at hu
    dsimp
    omega
  · have h : (univ.filter fun i => pattern A B i = (true,false)) = A \ B := by
      ext; simp [pattern]
    rw [h]
    have hu := card_sdiff_add_card_inter A B
    dsimp
    omega
  · congr 1
    ext; simp [pattern]

lemma simultaneous {A B C D : Finset Q} (ha : A.card = C.card) (hb : B.card = D.card)
    (hi : (A ∩ B).card = (C ∩ D).card) :
    ∃ a : Equiv.Perm Q, chosen A a = C ∧ chosen B a = D := by
  let e (z : Bool × Bool) : {i // pattern A B i = z} ≃ {i // pattern C D i = z} :=
    Fintype.equivOfCardEq (by rw [card_pattern,card_pattern,ha,hb,hi])
  let a := ((Equiv.sigmaFiberEquiv (pattern A B)).symm.trans
    (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv (pattern C D))
  have he (i : Q) : pattern C D (a i) = pattern A B i := (e _ ⟨i,rfl⟩).property
  refine ⟨a,?_,?_⟩
  · ext x
    obtain ⟨i,rfl⟩ := a.surjective x
    simpa [pattern] using (congrArg Prod.fst (he i)).symm
  · ext x
    obtain ⟨i,rfl⟩ := a.surjective x
    simpa [pattern] using (congrArg Prod.snd (he i)).symm

end Layer

end FiberBound
