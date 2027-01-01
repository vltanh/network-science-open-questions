module

public import CliqueSubdivisions.SimplicityCollisions

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {s m u : ℕ}

abbrev Word (s m : ℕ) := Slot m → Fin s
abbrev ListX (s u : ℕ) := Fin s → Fin (u+2)

def freq (w : Word s m) (i : Fin s) := (univ.filter fun j => w j = i).card

def Meets (w : Word s m) (x : ListX s u) := ∀ i, freq w i = (x i).val + 2

def pairs (w : Word s m) : Pairs m :=
  univ.filter fun p => p.1 ≠ p.2 ∧ w p.1 = w p.2

def cost (x : ListX s u) : ℝ := ∑ i, (x i).val * ((x i).val + 3 : ℝ)

@[simp] lemma mem_pairs (w : Word s m) (p : Pair m) :
    p ∈ pairs w ↔ p.1 ≠ p.2 ∧ w p.1 = w p.2 := by simp [pairs]

lemma valid_pairs (w : Word s m) : Valid (pairs w) := by
  intro p hp
  obtain ⟨h,h'⟩ := (mem_pairs w p).mp hp
  exact ⟨h,(mem_pairs _ _).mpr ⟨h.symm,h'.symm⟩⟩

lemma sum_freq (w : Word s m) : (∑ i, freq w i) = 2*m := by
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := w)
    (fun _ _ => mem_univ _)
  simpa only [freq, card_univ, Slot, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    mul_comm] using h.symm

private lemma pairs_freq (w : Word s m) (j : Slot m) :
    ((pairs w).filter fun p => p.1 = j).card = freq w (w j) - 1 := by
  let B := univ.filter fun k => w k = w j
  rw [show freq w (w j) = B.card by rfl, ← card_erase_of_mem (show j ∈ B by simp [B])]
  apply card_bij (fun p _ => p.2)
  · rintro ⟨i,k⟩ hp
    simp only [mem_filter, mem_pairs] at hp
    obtain ⟨⟨hne,he⟩,rfl⟩ := hp
    exact mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨mem_univ _,he.symm⟩⟩
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  · intro k hk
    obtain ⟨hne, hk'⟩ := mem_erase.mp hk
    exact ⟨(j,k),mem_filter.mpr ⟨(mem_pairs _ _).mpr ⟨hne.symm,(mem_filter.mp hk').2.symm⟩,
      rfl⟩,rfl⟩

lemma pairs_card {w : Word s m} {x : ListX s u} (h : Meets w x) :
    ((pairs w).card : ℝ) = 2*s + cost x := by
  have ha : (pairs w).card = ∑ j, (freq w (w j) - 1) := by
    rw [card_eq_sum_card_fiberwise (s := pairs w) (t := univ) (f := Prod.fst)
      (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun j _ => pairs_freq w j
  have hb : (∑ j, (freq w (w j) - 1)) = ∑ i, ((x i).val + 2) * ((x i).val + 1) := by
    rw [← sum_fiberwise univ w]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (g := fun _ => freq w i - 1) (fun j hj => by rw [(mem_filter.mp hj).2]),
      sum_const, smul_eq_mul]
    change freq w i * (freq w i - 1) = _
    rw [h i]
    rfl
  rw [ha,hb,cost]
  push_cast
  have hc : (2:ℝ)*s = ∑ _i : Fin s, (2:ℝ) := by simp [mul_comm]
  rw [hc, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def place (h : s ≤ m) (i : Slot s) : Slot m :=
  (Fin.castLE h i.1, i.2)

private lemma place_inj (h : s ≤ m) : Function.Injective (place h) := by
  intro i j he
  exact Prod.ext (Fin.ext (congrArg (fun k => k.1.val) he)) (congrArg (fun k : Slot m => k.2) he)

/-- Each vertex contributes a distinguished pair of stubs independently of its surplus. -/
def base (h : s ≤ m) : Pairs m :=
  univ.image fun i => (place h i, place h (turn i))

lemma base_card (h : s ≤ m) : ((base h).card : ℝ) = 2*s := by
  unfold base
  rw [card_image_of_injective _ (fun _ _ he => place_inj h (congrArg Prod.fst he)), card_univ]
  exact slots_eq s

lemma valid_base (h : s ≤ m) : Valid (base h) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  refine ⟨fun he => turn_ne i (place_inj h he).symm, mem_image.mpr ⟨turn i,mem_univ _, ?_⟩⟩
  simp

private abbrev Stubs (x : ListX s u) := Σ i, Fin ((x i).val + 2)

private def first (x : ListX s u) (i : Slot s) : Stubs x :=
  ⟨i.1, ⟨if i.2 then 1 else 0, by split <;> omega⟩⟩

private lemma first_inj (x : ListX s u) : Function.Injective (first x) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hij : i = j := congrArg Sigma.fst he
  subst j
  cases b <;> cases c <;> simp [first] at he ⊢

private lemma slot_count (x : ListX s u) (h : ∑ i, (x i).val = u)
    (hm : 2 * m = 2*s + u) : Fintype.card (Slot m) = Fintype.card (Stubs x) := by
  simp [Slot,Stubs,Fintype.card_prod,Fintype.card_sigma,sum_add_distrib,h]
  omega

private lemma meets_first (x : ListX s u) (e : Slot m ≃ Stubs x) :
    Meets (fun j => (e j).1) x := by
  intro i
  let B := (univ : Finset (Fin ((x i).val + 2)))
  rw [show (x i).val + 2 = B.card by simp [B]]
  symm
  apply card_bij (fun k _ => e.symm ⟨i,k⟩)
  · intro k _
    simp
  · intro _ _ _ _ he
    exact eq_of_heq (Sigma.mk.inj (e.symm.injective he)).2
  · intro j hj
    have he := (mem_filter.mp hj).2
    change (e j).1 = i at he
    subst i
    exact ⟨(e j).2,mem_univ _,e.symm_apply_apply _⟩

lemma allocate (x : ListX s u) (h : ∑ i, (x i).val = u) (hm : 2*m = 2*s+u) (hsm : s ≤ m) :
    ∃ w : Word s m, Meets w x ∧ base hsm ⊆ pairs w := by
  let e := Fintype.equivOfCardEq (slot_count x h hm)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (place hsm) (fun i => e.symm (first x i))
    (place_inj hsm) (e.symm.injective.comp (first_inj x))
  refine ⟨fun j => (e (σ j)).1, meets_first x (σ.trans e), ?_⟩
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  apply (mem_pairs _ _).mpr
  refine ⟨fun he => turn_ne i (place_inj hsm he).symm, ?_⟩
  simp [hσ,first,turn]

def baseline (h : s ≤ m) := accept (base h)

lemma baseline_pos (h : s ≤ m) (hs : 32 ≤ s) : 1/8 ≤ baseline h := by
  apply accept_pos (valid_base h)
  · rw [slots_eq]
    have : 32 ≤ (m:ℝ) := by exact_mod_cast hs.trans h
    linarith
  rw [base_card, slots_eq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

lemma allocated_loss {x : ListX s u} {w : Word s m} (hw : Meets w x)
    {h : s ≤ m} (hsub : base h ⊆ pairs w) (hs : 32 ≤ s) :
    baseline h - accept (pairs w) ≤ 10 * cost x / slots m := by
  have hc : ((pairs w \ base h).card : ℝ) = cost x := by
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),pairs_card hw,base_card]
    ring
  rw [← hc]
  apply accept_loss hsub (valid_pairs w)
  · rw [slots_eq]
    have : 32 ≤ (m:ℝ) := by exact_mod_cast hs.trans h
    linarith
  rw [base_card, slots_eq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

end

end CliqueSubdivisions.Simplicity
