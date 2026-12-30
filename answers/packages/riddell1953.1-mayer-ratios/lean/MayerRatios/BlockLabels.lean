module

public import MayerRatios.TestKernel

@[expose] public section

namespace MayerRatios.Test.Block

open Finset SimpleGraph Graft
open scoped Classical
noncomputable section

variable {ι : Type}

/-- The outer none is the test particle. The inner none marks the distinguished vertex. -/
abbrev Full (ι : Type) := Option (Option ι)
abbrev Inside (s : Finset ι) := Option (Branch s)
abbrev Outside (s : Finset ι) := Option (Trunk s)

def inner (s : Finset ι) : Inside s ↪ Option ι :=
  ⟨Option.map Subtype.val,Option.map_injective Subtype.val_injective⟩

def left (s : Finset ι) : Inside s ↪ Full ι :=
  ⟨fun a => some (inner s a),fun _ _ h => (inner s).injective (Option.some.inj h)⟩

def right (s : Finset ι) : Outside s ↪ Full ι :=
  ⟨Option.map (fun i => some i.val),
    Option.map_injective (fun _ _ h => Subtype.ext (Option.some.inj h))⟩

@[simp] lemma left_ne_root (s : Finset ι) (a : Inside s) : left s a ≠ none := by
  exact Option.some_ne_none _

@[simp] lemma root_ne_left (s : Finset ι) (a : Inside s) : none ≠ left s a :=
  (left_ne_root s a).symm

@[simp] lemma right_none (s : Finset ι) : right s none = none := rfl

@[simp] lemma right_eq_root (s : Finset ι) (b : Outside s) : right s b = none ↔ b = none := by
  exact ⟨fun h => (right s).injective (show right s b = right s none from h),
    fun h => congrArg (right s) h⟩

@[simp] lemma left_ne_right (s : Finset ι) (a : Inside s) (b : Outside s) :
    left s a ≠ right s b := by
  cases b with
  | none => exact left_ne_root s a
  | some j =>
    cases a with
    | none => exact fun h => (Option.some_ne_none j.val) (Option.some.inj h).symm
    | some i =>
      intro h
      have e : i.val = j.val := Option.some.inj (Option.some.inj h)
      exact j.property (e ▸ i.property)

@[simp] lemma right_ne_left (s : Finset ι) (b : Outside s) (a : Inside s) :
    right s b ≠ left s a := (left_ne_right s a b).symm

lemma sides (s : Finset ι) (v : Full ι) :
    (∃ a, left s a = v) ∨ (∃ b, right s b = v) := by
  rcases v with _|(_|i)
  · exact .inr ⟨none,rfl⟩
  · exact .inl ⟨none,rfl⟩
  · by_cases hi : i ∈ s
    · exact .inl ⟨some ⟨i,hi⟩,rfl⟩
    · exact .inr ⟨some ⟨i,hi⟩,rfl⟩

lemma unrooted_sides (s : Finset ι) (v : Option ι) :
    (∃ a, inner s a = v) ∨ (∃ j : Trunk s, some j.val = v) := by
  cases v with
  | none => exact .inl ⟨none,rfl⟩
  | some i =>
    by_cases hi : i ∈ s
    · exact .inl ⟨some ⟨i,hi⟩,rfl⟩
    · exact .inr ⟨⟨i,hi⟩,rfl⟩

lemma mem_side (s : Finset ι) (i : ι) : (∃ a, inner s a = some i) ↔ i ∈ s := by
  constructor
  · rintro ⟨_|a,h⟩
    · cases h
    · exact (show a.val = i from Option.some.inj h) ▸ a.property
  · exact fun hi => ⟨some ⟨i,hi⟩,rfl⟩

/-- After removing the test particle there are no edges across the cut. -/
def Separated (s : Finset ι) (G : SimpleGraph (Full ι)) : Prop :=
  ∀ a b, G.Adj (left s a) (right s b) → b = none

def portion (s : Finset ι) (G : SimpleGraph (Full ι)) :=
  G.comap (left s)

def remainder (s : Finset ι) (G : SimpleGraph (Full ι)) :=
  G.comap (right s)

/-- Endpoints in the marked component that touch the test particle. -/
def contacts (s : Finset ι) (G : SimpleGraph (Full ι)) : Finset (Inside s) :=
  univ.filter fun a => G.Adj (left s a) none

lemma contact_iff {s : Finset ι} {G : SimpleGraph (Full ι)} {a : Inside s} :
    a ∈ contacts s G ↔ G.Adj (left s a) none := by simp [contacts]

/-- The constraints on a distinguished connected component, its complement and the root bonds. -/
def Suitable (s : Finset ι) (G : SimpleGraph (Full ι)) : Prop :=
  (portion s G).Connected ∧ (remainder s G).Connected ∧
    (contacts s G).Nonempty ∧ Separated s G

lemma label_count [Fintype ι] (s : Finset ι) :
    Fintype.card (Option ι) = Fintype.card (Branch s) + Fintype.card (Trunk s) + 1 := by
  rw [Fintype.card_option,Fintype.card_subtype_compl]
  have h : Fintype.card (Branch s) ≤ Fintype.card ι :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Nat.add_sub_of_le h]

end
end MayerRatios.Test.Block
