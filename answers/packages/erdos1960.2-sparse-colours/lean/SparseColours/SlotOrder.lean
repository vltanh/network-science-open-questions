module

public import SparseColours.ReservedSlots

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Shift

open SparseColours.Occ

variable {V : Type} [Fintype V] {M t L : ℕ}

/-- Reindexing by the destinations of the positions preserves the uniform simple word. -/
def move (π : Equiv.Perm (Fin M)) : Equiv.Perm (Fresh V M) where
  toFun w := ⟨fun i => w.val (π.symm i), w.property.comp π.symm.injective⟩
  invFun w := ⟨fun i => w.val (π i), w.property.comp π.injective⟩
  left_inv w := by apply Subtype.ext; funext; simp
  right_inv w := by apply Subtype.ext; funext; simp

def selectedBag (w : Fin M → Pair V) (s : Finset (Fin M)) := s.val.map w

lemma selected_mono (w : Fin M → Pair V) : Monotone (selectedBag w) :=
  fun _ _ h => Multiset.map_le_map (val_le_iff.mpr h)

lemma moved_prefix (π : Equiv.Perm (Fin M)) (w : Fresh V M) (m : ℕ) :
    prefixBag (move π w) m =
      selectedBag w.val (univ.filter fun i => (π i).val < m) := by
  have he : (↑((List.ofFn π.symm).take m) : Multiset (Fin M)) =
      (univ.filter fun i => (π i).val < m).val := by
    rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr ((List.take_sublist _ _).nodup
      (List.nodup_ofFn.mpr π.symm.injective))) (Finset.nodup _)]
    intro i
    rw [Multiset.mem_coe,List.mem_take_iff_getElem,mem_val,mem_filter]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [List.getElem_ofFn] at h
      subst i
      rw [π.apply_symm_apply]
      exact ⟨mem_univ _,(lt_min_iff.mp hj).1⟩
    · rintro ⟨_,hi⟩
      refine ⟨(π i).val,lt_min hi (by rw [List.length_ofFn]; exact (π i).isLt),?_⟩
      rw [List.getElem_ofFn]
      exact π.symm_apply_apply i
  rw [selectedBag,← he,Multiset.map_coe,List.map_take,List.map_ofFn]
  rfl

def indexOf (s : Finset (Fin t)) (i : Fin t) (h : i ∈ s) : Fin s.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe s) (⟨i,h⟩ : ↥s)

private lemma index_inj (s : Finset (Fin t)) {i j : Fin t} {hi : i ∈ s} {hj : j ∈ s}
    (h : (indexOf s i hi).val = (indexOf s j hj).val) : i = j :=
  congrArg Subtype.val ((Fintype.equivFinOfCardEq (Fintype.card_coe s)).injective (Fin.ext h))

/-- The first L positions stay in their relative order. Slots from the final t
positions are placed before them if in S and after them otherwise. -/
def position (L : ℕ) (S : Finset (Fin t)) : Fin (L+t) → ℕ :=
  Fin.addCases (fun i : Fin L => S.card + i.val) (fun j : Fin t =>
    if hj : j ∈ S then (indexOf S j hj).val
    else S.card + L + (indexOf Sᶜ j (mem_compl.mpr hj)).val)

@[simp] lemma position_core (S : Finset (Fin t)) (i : Fin L) :
    position L S (Fin.castAdd t i) = S.card + i.val := by
  simp [position]

lemma position_front (L : ℕ) {S : Finset (Fin t)} {j : Fin t} (h : j ∈ S) :
    position L S (Fin.natAdd L j) = (indexOf S j h).val := by
  simp [position,h]

lemma position_back (L : ℕ) {S : Finset (Fin t)} {j : Fin t} (h : j ∉ S) :
    position L S (Fin.natAdd L j) =
      S.card + L + (indexOf Sᶜ j (mem_compl.mpr h)).val := by
  simp [position,h]

lemma position_lt (L : ℕ) (S : Finset (Fin t)) (i : Fin (L+t)) :
    position L S i < L+t := by
  have hs := (card_le_univ S).trans_eq (Fintype.card_fin t)
  cases i using Fin.addCases with
  | left i => rw [position_core]; omega
  | right j =>
    by_cases h : j ∈ S
    · rw [position_front L h]; omega
    · rw [position_back L h]
      have hh : Sᶜ.card = t - S.card := by rw [card_compl,Fintype.card_fin]
      omega

private lemma separated (S : Finset (Fin t)) (i : Fin L) (j : Fin t) :
    position L S (Fin.castAdd t i) ≠ position L S (Fin.natAdd L j) := by
  rw [position_core]
  by_cases h : j ∈ S
  · rw [position_front L h]; omega
  · rw [position_back L h]; omega

lemma position_injective (L : ℕ) (S : Finset (Fin t)) :
    Function.Injective (position L S) := by
  intro i j
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [position_core,Nat.add_right_inj]
      exact fun h => congrArg _ (Fin.ext h)
    | right j => exact fun h => (separated S i j h).elim
  | right i =>
    cases j using Fin.addCases with
    | left j => exact fun h => (separated S j i h.symm).elim
    | right j =>
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · rw [position_front L hi,position_front L hj]
        exact fun h => congrArg _ (index_inj S h)
      · rw [position_front L hi,position_back L hj]; omega
      · rw [position_back L hi,position_front L hj]; omega
      · rw [position_back L hi,position_back L hj,Nat.add_right_inj]
        exact fun h => congrArg _ (index_inj Sᶜ h)

def arrange (L : ℕ) (S : Finset (Fin t)) : Equiv.Perm (Fin (L+t)) :=
  Equiv.ofBijective (fun i => ⟨position L S i,position_lt L S i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => position_injective L S (congrArg Fin.val h),rfl⟩)

/-- Keep all front slots and the first k of the undisturbed positions. -/
def readSet (L : ℕ) (S : Finset (Fin t)) (k : ℕ) : Finset (Fin (L+t)) :=
  univ.filter (Fin.addCases (motive:=fun _ => Prop)
    (fun i : Fin L => i.val < k) (fun j : Fin t => j ∈ S))

@[simp] lemma read_core (S : Finset (Fin t)) (i : Fin L) (k : ℕ) :
    Fin.castAdd t i ∈ readSet L S k ↔ i.val < k := by
  simp [readSet]

@[simp] lemma read_outer (L : ℕ) (S : Finset (Fin t)) (j : Fin t) (k : ℕ) :
    Fin.natAdd L j ∈ readSet L S k ↔ j ∈ S := by
  simp [readSet]

lemma read_subset {S T : Finset (Fin t)} {a b : ℕ} (h : S ⊆ T) (hab : a ≤ b) :
    readSet L S a ⊆ readSet L T b := by
  intro i
  cases i using Fin.addCases with
  | left i => simp only [read_core]; exact fun hi => hi.trans_le hab
  | right j => simp only [read_outer]; exact fun hj => h hj

lemma read_arranged (w : Fresh V (L+t)) (S : Finset (Fin t)) {m : ℕ}
    (ht : t ≤ m) (hL : m ≤ L) :
    prefixBag (move (arrange L S) w) m =
      selectedBag w.val (readSet L S (m-S.card)) := by
  rw [moved_prefix]
  apply congrArg (selectedBag w.val)
  ext i
  rw [mem_filter,iff_true_intro (mem_univ i),true_and]
  change position L S i < m ↔ _
  cases i using Fin.addCases with
  | left i => rw [position_core,read_core]; omega
  | right j =>
    have hs := (card_le_univ S).trans_eq (Fintype.card_fin t)
    rw [read_outer]
    by_cases h : j ∈ S
    · rw [position_front L h]
      exact iff_of_true (by omega) h
    · rw [position_back L h]
      exact iff_of_false (by omega) h


variable {A : Type} {F : Multiset (Pair V) → A}

lemma erase_spares (hF : ignoresLeaves F) (w : Fin M → Pair V) {S T : Finset (Fin M)}
    (h : T ⊆ S) (hel : ∀ i ∈ S, i ∉ T → spare w i) :
    F (selectedBag w S) = F (selectedBag w T) := by
  have hu (R : Finset (Fin M)) (hr : R ⊆ S \ T) :
      F (selectedBag w (R ∪ T)) = F (selectedBag w T) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert i R hi ih =>
      have hm := mem_sdiff.mp (hr (mem_insert_self _ _))
      have hs := hel i hm.1 hm.2
      have hn : i ∉ R ∪ T := by simp only [mem_union,not_or]; exact ⟨hi,hm.2⟩
      have he : selectedBag w (insert i R ∪ T) = w i ::ₘ selectedBag w (R ∪ T) := by
        rw [insert_union,← cons_eq_insert _ _ hn,selectedBag,cons_val,Multiset.map_cons]
        rfl
      rw [he]
      refine (hF _ _ ?_).trans (ih (Subset.trans (subset_insert _ _) hr))
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp ha
      exact hs j (fun he => hn (he ▸ (mem_val.mp hj)))
  simpa only [sdiff_union_of_subset h] using hu (S \ T) (by rfl)

lemma ignore_outer (hF : ignoresLeaves F) (w : Fin (L+t) → Pair V)
    {S T : Finset (Fin t)} (h : T ⊆ S)
    (hel : S \ T ⊆ eligible (Fin.natAddEmb L) w) (k : ℕ) :
    F (selectedBag w (readSet L S k)) = F (selectedBag w (readSet L T k)) := by
  apply erase_spares hF w (read_subset h le_rfl)
  intro i hi hj
  cases i using Fin.addCases with
  | left i => exact (hj ((read_core _ _ _).mpr ((read_core _ _ _).mp hi))).elim
  | right j =>
    exact mem_eligible.mp (hel (mem_sdiff.mpr
      ⟨(read_outer _ _ _ _).mp hi,fun h => hj ((read_outer _ _ _ _).mpr h)⟩))


end SparseColours.Shift
